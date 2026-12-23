"""Verify proof-explanation ownership and publish after each whole unit. Keep old archive readable for replay."""
import argparse,hashlib,json,re,unicodedata
from copy import copy,deepcopy
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E

W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
DOCUMENT='word/document.xml'
OLD='إشارة - برهان'
TITLE='إشارة توضيح برهان'
APPENDIX='ملحق إشارات توضيح البرهان'
TAG='AuthorProofExplanationAppendix'
APP='7BE90000'
ROW='76EBF000'
ROW_DESCRIPTION='76EBF003'
REVIEW=Path(__file__).resolve().parents[1]/'review'
LABELS=REVIEW/'proof-explanation-appendix-index.json'
DESCRIPTION='مستعملة في القبليات والقضايا ٠–٣٠ من الباب الأول، ولشرح القسم الرابع من الوصل ٣٥ في الباب الثاني. موضعها ملحق مستقلّ بعد المتن؛ وظيفتها شرح مسلك البرهان خارج خطواته وترقيمها.'
MAP=(
 ('preliminaries-proof-signals.json',0x76EB0000,'قبليات'),
 ('proposition-proof-signals-0-9.json',0x77E90000,'قضايا'),
 ('proposition-proof-signals-10-20.json',0x77E90200,'قضايا'),
 ('proposition-proof-signals-21-30.json',0x77E90400,'قضايا'),
)
ARS=str.maketrans('0123456789','٠١٢٣٤٥٦٧٨٩')
def c14n(n):return E.tostring(n,method='c14n',exclusive=True,with_comments=True)
def tx(p):return ''.join(n.text or '' for n in p.iter(W+'t')).strip()
def same(t,msg):
 if not t:raise ValueError(msg)
def attrs(**v):return {W+k:str(a) for k,a in v.items()}
def one_text(p,t):
 ns=list(p.iter(W+'t'))
 same(len(ns)==1,('expected one native text run',p.get(A)))
 ns[0].text=t
def rows(path):
 for f,base,family in MAP:
  m=json.loads((path/f).read_bytes())
  for i,s in enumerate(m['sections']):
   j=i if family=='قبليات' else s['number']
   k=base+0x20*i
   label=(('القبليات، موضع '+str(i+1).translate(ARS)) if family=='قبليات' else
          'القضية '+str(j).translate(ARS))
   yield {'id':f'{k:08X}','pids':[f'{k+q:08X}' for q in range(len(s['paras'])+1)],
          'before':s['before'],'label':label,'paras':s['paras'],'family':family,'number':j}
 s=json.loads((path/'w35-proof-signal-cites.json').read_bytes())['sections'][0]
 yield {'id':'78803500','pids':['78803500','78803501'],'before':s['before'],
        'label':'الوصل ٣٥، القسم الرابع','paras':s['paras'],'family':'وصل','number':35}
def find_legacy(body):
 sdts=[s for s in body.findall(W+'sdt') if (n:=s.find(W+'sdtPr/'+W+'tag')) is not None and n.get(W+'val')==TAG]
 same(len(sdts)<=1,'duplicate proof-appendix container')
 return sdts[0] if sdts else None
def glossary(root, archived):
    by={p.get(A):p for p in root.iter(W+'p') if p.get(A) in (ROW,ROW_DESCRIPTION)}
    same(set(by)=={ROW,ROW_DESCRIPTION},'missing proof explanation terminology cells')
    return by

def old_glossary(path):
    return json.loads((path/'preliminaries-proof-signals.json').read_bytes())['front_row'][3]

def labels_from(path):
    fn=path/'proof-explanation-appendix-index.json'
    data=json.loads(fn.read_bytes())
    same(data['title']==TITLE and data['policy']=='outside-proof-body','incorrect appendix policy')
    labels=data['labels']
    same(all(isinstance(x,str) and x.strip() for x in labels.values()),'empty note context')
    scopes=data.get('scope_anchors',{})
    same(set(scopes)==set(labels),'proof anchors missing from association index')
    return labels

def proof_fence(b, archive=None):
    tocs=[p for p in b.findall(W+'sdt') if (t:=p.find(W+'sdtPr/'+W+'tag')) is not None and t.get(W+'val')=='ClassicDetailedTOC']
    same(len(tocs)==1,'expected one detailed TOC')
    end=[p for p in b.findall(W+'p') if p.get(A)=='18BD28BE']
    same(len(end)==1 and end[0].find(W+'pPr/'+W+'sectPr') is not None,'end of main proof material moved')
    sub=[p for p in b[b.index(end[0])+1:b.index(tocs[0])] if p is not archive]
    same([p.get(A) for p in sub]==['494E5E36','4579896A'] and not any(tx(p) for p in sub),
         'unexpected prose between book ending and detailed index')
    if archive is not None:same(archive.getnext() is tocs[0], 'appendix misplaced')
    return tocs[0]

def verify_archive(root,path=REVIEW,strict=True,*,allow_legacy_q8=False,allow_legacy_q9=False):
    b=root.find(W+'body')
    if local_wrappers(b):return verify_local(root,path,strict=strict,allow_legacy_q8=allow_legacy_q8,allow_legacy_q9=allow_legacy_q9)
    archive=find_legacy(b)
    same(archive is not None,'proof explanation appendix missing')
    proof_fence(b,archive)
    entries={r['id']:r for r in rows(path)}
    labels=labels_from(path) if strict else None
    if strict:
        same(set(labels)==set(entries),'appendix locator inventory differs from source')
        scope=json.loads((path/'proof-explanation-appendix-index.json').read_bytes())['scope_anchors']
        ids={p.get(A) for s in b if s is not archive for p in s.iter(W+'p')}
        same(set(scope.values())<=ids,'one or more note references lost their source anchor')
    c=archive.find(W+'sdtContent');same(c is not None,'missing appendix content')
    ps=list(c);same(ps and all(p.tag==W+'p' for p in ps) and ps[0].get(A)==APP and tx(ps[0])==APPENDIX,
         'unexpected appendix contents or heading')
    seen=set(); i=1; count=0
    while i<len(ps):
        key=ps[i].get(A);same(key in entries and key not in seen and tx(ps[i])==TITLE,('invalid appendix packet',key))
        r=entries[key]
        n=len(r['pids'])
        block=ps[i:i+n+1]
        lid=f'{0x7BE90001+count:08X}'
        same(len(block)==n+1 and block[1].get(A)==lid and tx(block[1]).startswith('الموضع: ')
             and [p.get(A) for p in block[2:]]==r['pids'][1:],('note locator or body shape',key))
        if strict:
            same(tx(block[1])=='الموضع: '+labels[key],('incorrect proof attribution',key))
            same([tx(p) for p in block[2:]]==r['paras'],('appendix proof explanation text drift',key))
        seen.add(key);count+=1;i+=len(block)
    if strict:same(seen==set(entries),'not all source sections have a published explanation')
    pids={k for r in entries.values() for k in r['pids']}
    for x in b:
        if x is archive:continue
        same(all(p.get(A) not in pids and tx(p)!=OLD and
                 (tx(p)!=TITLE or p.get(A)==ROW) for p in x.iter(W+'p')),
             'legacy or duplicate proof explanation remains in the body')
    cells=glossary(root,True)
    same(tx(cells[ROW])==TITLE and tx(cells[ROW_DESCRIPTION])==DESCRIPTION,'glossary does not describe the appendix')
    return {'notes':count,'paragraphs':len(ps)-1-2*count,'appendix_tag':TAG}

def strip_published_appendix(root,path=REVIEW):
    b=root.find(W+'body')
    archive=find_legacy(b); local=local_wrappers(b)
    if archive is None and not local:return False
    verify_archive(root,path,strict=False,allow_legacy_q8=True,allow_legacy_q9=True)
    for s in ([archive] if archive is not None else local.values()):b.remove(s)
    cells=glossary(root,False)
    one_text(cells[ROW],OLD)
    one_text(cells[ROW_DESCRIPTION],old_glossary(path))
    return True

def paragraph(template,pid,text,heading=False,pagebreak=False):
 p=deepcopy(template);p.set(A,pid);one_text(p,text)
 if heading:
  pr=p.find(W+'pPr')
  for tag in ('pStyle','keepNext','keepLines','pageBreakBefore'):
   found=pr.find(W+tag)
   if found is not None:pr.remove(found)
  E.SubElement(pr,W+'pStyle',attrs(val='Heading1'))
  E.SubElement(pr,W+'keepNext',attrs(val='1'))
  E.SubElement(pr,W+'keepLines',attrs(val='1'))
  if pagebreak:E.SubElement(pr,W+'pageBreakBefore',attrs(val='1'))
 return p
def place(root,path,labels=None):
 b=root.find(W+'body');same(find_contents(b) is None,'unexpected existing appendix')
 current_labels=labels if labels is not None else labels_from(path)
 toc_anchor=proof_fence(b)
 allp=[p for p in b.iter(W+'p') if p.get(A)]
 idx={p.get(A):p for p in allp};same(len(idx)==len(allp),'duplicate native IDs')
 by=list(rows(path));known={r['id'] for r in by}
 same({p.get(A) for p in allp if tx(p)==OLD}==known|{ROW},'missing or unmanaged old title')
 same(not any(tx(p)==TITLE for p in allp),'new title outside appendix before migration')
 same(set(current_labels)==known,'proof association index must be complete')
 for r in by:
  ps=[idx[k] for k in r['pids']]
  same(all(p.getparent() is b for p in ps) and [tx(p) for p in ps]==[OLD,*r['paras']],
       ('unrecognized working block',r['id']))
  u=b.index(ps[0]);same(list(b[u:u+len(ps)])==ps,('noncontiguous working block',r['id']))
  r['order']=u
  r['label']=current_labels[r['id']]
 allids={k for r in by for k in r['pids']}
 proofs=[(p.get(A),c14n(p)) for p in b if p.get(A) not in allids and p.tag!=W+'sectPr']
 toc=[x for x in b.findall(W+'sdt') if (n:=x.find(W+'sdtPr/'+W+'tag')) is not None and n.get(W+'val')=='ClassicDetailedTOC']
 same(len(toc)==1 and list(b)[-1].tag==W+'sectPr' and b.index(toc[0]) < len(b)-1,'original TOC/terminal section fence')
 parent=E.Element(W+'sdt');pr=E.SubElement(parent,W+'sdtPr')
 E.SubElement(pr,W+'alias',attrs(val=APPENDIX));E.SubElement(pr,W+'tag',attrs(val=TAG))
 wrapped=E.SubElement(parent,W+'sdtContent')
 order=sorted(by,key=lambda n:n['order'])
 first=idx[order[0]['id']]; first_body=idx[order[0]['pids'][1]]
 newids=[APP]+[f'{0x7BE90001+i:08X}' for i in range(len(order))]
 same(not set(newids)&idx.keys(),'appendix ID collision')
 wrapped.append(paragraph(first,APP,APPENDIX,heading=True,pagebreak=False))
 for r,k in zip(order,newids[1:],strict=True):
  # Label is outside proof and outside the heading's exact literal.
  label=paragraph(first_body,k,'الموضع: '+r['label'])
  pp=label.find(W+'pPr')
  e=E.Element(W+'keepNext',attrs(val='1')); st=pp.find(W+'pStyle')
  pp.insert(pp.index(st)+1 if st is not None else 0,e)
  heading=idx[r['id']]
  one_text(heading,TITLE)
  wrapped.append(heading);wrapped.append(label)
  for n in r['pids'][1:]:wrapped.append(idx[n])
 one_text(idx[ROW],TITLE)
 one_text(idx[ROW_DESCRIPTION],DESCRIPTION)
 same(list(b)[-1].tag==W+'sectPr','appendix insertion fence')
 b.insert(b.index(toc_anchor),parent)
 nonmanaged=[(p.get(A),c14n(p)) for p in b if p is not parent and p.tag!=W+'sectPr']
 # Whole unaffected subtree comparison: the single known front glossary cell changes.
 before=[(k,v) for k,v in proofs]
 dif=[i for i,(x,y) in enumerate(zip(before,nonmanaged,strict=True)) if x!=y]
 same(len(dif)==1,('unexpected edit outside notes/glossary',dif))
 same(any(p.get(A)==ROW for p in [x for x in b if x is not parent and x.tag!=W+'sectPr'][dif[0]].iter(W+'p')),'non-glossary change')
 same(all(not any(p.get(A) in allids for p in x.iter(W+'p')) for x in b if x is not parent),'main text retains managed proof explanations')
 verify_archive(root,path,strict=labels is None)
 return {'note_count':len(order),'text_paragraphs':sum(len(x['paras']) for x in order),'inside_main':0,'exact_title':TITLE,'notes':[{k:r[k] for k in ('id','label','before')} for r in order]}
LOCAL_TAG='AuthorProofExplanationsAtUnitEnd:'
LOCAL_DESCRIPTION='تُلحق بكل قبليّ أو قضيّة أو وصل بعد تمام وحدته، خارج خطوات البرهان وترقيمه. وهي شرحٌ لمسلكه ومآخذه ومقدار ما يثبت بها.'
LOCAL_PROSE_FORBIDDEN=re.compile(
    r'(?<!\w)(?:[وف]?من\s+(?:جعل|قال|ذهب\s+الى|يرى|زعم|يجعل|يقول|ادعى|يدعي|يزعم|اراد|احتج|يحتج)|(?:فان|ان)\s+قيل|[وف]?الجواب(?=[:：])|هذا\s+(?:هو\s+)?موضع\s+النظر)(?!\w)'
)
def verify_local_prose(notes):
    for t in notes:
        norm=''.join(c for c in unicodedata.normalize('NFD',t) if unicodedata.category(c)!='Mn')
        same('؟' not in norm and '?' not in norm and not LOCAL_PROSE_FORBIDDEN.search(norm),
             ('forbidden formula in proof explanation',t))

QABLI_OWNERS=(
 ('77A20001','18849105'),
 ('18849105','76E00021'),
 ('0CC05974','76E00031'),
 ('47EE5C14','76E00041'),
 ('76E30000','6C0E0240'),
 ('58E6B043','76E00051'),
 ('0073B6D3','6BD3321C'),
)

def local_wrappers(b):
    result={}
    for s in b.findall(W+'sdt'):
        tag=s.find(W+'sdtPr/'+W+'tag')
        val=tag.get(W+'val','') if tag is not None else ''
        if not val.startswith(LOCAL_TAG):continue
        k=val[len(LOCAL_TAG):]
        same(k and k not in result,('repeated proof explanation owner',k))
        result[k]=s
    return result

def find_contents(b):
    legacy=find_legacy(b)
    local=local_wrappers(b)
    same(not (legacy is not None and local),'mixed proof explanation placement')
    return legacy if legacy is not None else next(iter(local.values()),None)

def published_description(b):
    return LOCAL_DESCRIPTION if local_wrappers(b) else DESCRIPTION

Q8_OWNER='51048D67'
Q8_PACKET='77E90100'
Q8_LAST='4AA362E1'
Q8_END_SPACER='5D7AEB6D'
Q9_HEADING='3F887828'
Q9_PRELUDE=('76E70011','76E70012','76E70013')
Q9_PACKET='77E90120'
Q9_LAST='7B368409'
Q10_HEADING='1F9F01CE'
Q10_EDGE='6C1E0240'
Q10_FIRST_NOTE='0DB0E199'
Q10_OPENING=(Q10_FIRST_NOTE,'55CB60FB','0ADC3697','76E70021','76E70022','76E70023')

def q8_prelude_fence(body,idx,path):
    # Only this typed prelude opens the next unit here. Ordinary clarification
    # notes are not next-unit fences.
    manifest=json.loads((path/'chapter-one-q2-q12-explanations.json').read_bytes())
    prelude=[s for s in manifest['sections'] if s['id']==Q9_PRELUDE[0]]
    same(len(prelude)==1 and prelude[0]['before']==Q9_HEADING and
         prelude[0]['title']=='تمهيد' and len(prelude[0]['paras'])==2,
         'unexpected Q9 prelude source')
    keys=(Q8_LAST,Q8_END_SPACER)+Q9_PRELUDE+(Q9_HEADING,)
    same(all(k in idx for k in keys),'missing Q8–Q9 transition')
    nodes=[idx[k] for k in keys]
    same(all(p.getparent() is body for p in nodes) and not tx(nodes[1]) and
         tx(nodes[2])=='تمهيد' and all(tx(p) for p in nodes[3:5]) and
         tx(nodes[-1]).startswith('القضية ٩'),'unexpected Q8–Q9 transition')
    wrapper=local_wrappers(body).get(Q8_OWNER)
    from review_ibn_taymiyya_genus_signal import exact_nodes
    ordinary=exact_nodes(body)
    window=list(body)[body.index(nodes[0]):body.index(nodes[-1])+1]
    same(window in ([*nodes[:2],*ordinary,*nodes[2:]],
                    [*nodes[:2],*ordinary,wrapper,*nodes[2:]],
                    [*nodes[:2],*ordinary,*nodes[2:-1],wrapper,nodes[-1]]),
         'unexpected Q8–Q9 adjacency')
    return Q9_PRELUDE[0]

def q9_prelude_fence(body,idx,path):
    manifest=json.loads((path/'chapter-one-q2-q12-explanations.json').read_bytes())
    note=[r for r in manifest['sections'] if r['id']==Q10_OPENING[3]]
    same(len(note)==1 and note[0]['before']==Q10_HEADING and
         note[0]['title']=='إشارة - توضيح' and len(note[0]['paras'])==2,
         'unexpected Q10 clarification source')
    keys=(Q9_LAST,)+Q10_OPENING+(Q10_EDGE,)
    same(all(k in idx for k in keys),'missing Q9–Q10 transition')
    nodes=[idx[k] for k in keys]
    same(all(p.getparent() is body for p in nodes) and
         tx(nodes[1])=='ملحوظة سابقة لقضية ١٠' and bool(tx(nodes[2])) and not tx(nodes[3]) and
         tx(nodes[4])=='إشارة - توضيح' and all(tx(p) for p in nodes[5:7]) and
         tx(nodes[-1]).startswith('القسم الثالث:'),'unexpected Q9–Q10 transition')
    wrapper=local_wrappers(body).get(Q9_HEADING)
    window=list(body)[body.index(nodes[0]):body.index(nodes[-1])+1]
    same(window in (nodes,[nodes[0],wrapper,*nodes[1:]],[*nodes[:-1],wrapper,nodes[-1]]),
         'unexpected Q9–Q10 adjacency')
    return Q10_FIRST_NOTE

def owner_plan(root,path):
    import re
    from apply_proposition_proof_signals import section_starts
    b=root.find(W+'body'); labels=labels_from(path)
    scopes=json.loads((path/'proof-explanation-appendix-index.json').read_bytes())['scope_anchors']
    entries={r['id']:r for r in rows(path)}
    same(set(labels)==set(scopes)==set(entries),'incomplete proof explanation association')
    idx={}
    for p in b.iter(W+'p'):
        k=p.get(A)
        if not k:continue
        same(k not in idx,('duplicate native ID',k));idx[k]=p
    def top(p):
        while p.getparent() is not b:
            p=p.getparent()
            same(p is not None,'proof marker outside document body')
        return p
    prows=[r for r in entries.values() if r['family']=='قضايا']
    same([r['number'] for r in prows]==list(range(31)),'unexpected case inventory')
    starts=section_starts(); owners={}
    for n,r in enumerate(prows):
        start='2BAF6E24' if n==0 else prows[n-1]['before']
        fence=starts.get(r['before'],r['before'])
        if r['id']==Q8_PACKET:
            same((n,start,fence)==(8,Q8_OWNER,Q9_HEADING),'unexpected Q8 endpoints')
            fence=q8_prelude_fence(b,idx,path)
        if r['id']==Q9_PACKET:
            same((n,start,fence)==(9,Q9_HEADING,Q10_EDGE),'unexpected Q9 endpoints')
            fence=q9_prelude_fence(b,idx,path)
        same(tx(idx[start]).startswith('القضية '+str(n).translate(ARS)),('unexpected case heading',n,start))
        owners[r['id']]=(start,fence)
    for k,r in entries.items():
        if r['family']=='قضايا':continue
        if r['family']=='وصل':
            owners[k]=('7576D546','73DA6216')
            same(tx(idx['7576D546'])=='الوصل ٣٥' and tx(idx['73DA6216']).startswith('الوصل ٣٦'),'unexpected connection endpoints')
        else:
            match=re.match(r'^قبلي\s+([٠-٦])(?=،|\s|$)',labels[k])
            same(match is not None,('unrecognized outer preliminaries owner',k,labels[k]))
            owners[k]=QABLI_OWNERS[int(match[1].translate(str.maketrans('٠١٢٣٤٥٦','0123456')))]
    result={}
    for k,(s,f) in owners.items():
        same(all(x in idx for x in (s,f,scopes[k])),('missing exact unit boundary',k,s,f,scopes[k]))
        start,fence,scope=(top(idx[x]) for x in (s,f,scopes[k]))
        same(b.index(start)<=b.index(scope)<b.index(fence),('proof explanation falls outside its named unit',k,s,f,scopes[k]))
        result[k]=(s,fence)
    same(len({v[0] for v in result.values()})==39 and len({b.index(v[1]) for v in result.values()})==39,'unexpected unit inventory')
    return b,entries,labels,result

def verify_local(root,path=REVIEW,strict=True,*,allow_legacy_q8=False,allow_legacy_q9=False):
    b,entries,labels,plan=owner_plan(root,path)
    wrappers=local_wrappers(b)
    same(find_legacy(b) is None,'legacy appendix remains')
    same(not any(p.get(A)==APP for p in b.iter(W+'p')),'legacy appendix heading remains')
    proof_fence(b)
    known={k for r in entries.values() for k in r['pids']}
    seen=[]; text_count=0
    expected={v[0] for v in plan.values()}
    same(set(wrappers)<=expected and (not strict or set(wrappers)==expected),'local note owner inventory drift')
    for owner,s in wrappers.items():
        content=s.find(W+'sdtContent'); same(content is not None,'missing local content')
        ps=list(content); i=0
        same(ps and all(p.tag==W+'p' for p in ps),('nonparagraph in note wrapper',owner))
        while i<len(ps):
            k=ps[i].get(A)
            successor=s.getnext()
            legacy_q8=(allow_legacy_q8 and k==Q8_PACKET and owner==Q8_OWNER and
                       successor is not None and successor.get(A)==Q9_HEADING)
            legacy_q9=(allow_legacy_q9 and k==Q9_PACKET and owner==Q9_HEADING and
                       successor is not None and successor.get(A)==Q10_EDGE)
            same(k in entries and k not in seen and plan[k][0]==owner and
                 (successor is plan[k][1] or legacy_q8 or legacy_q9) and tx(ps[i])==TITLE,
                 ('misplaced or duplicate explanation',k,owner))
            r=entries[k]; n=len(r['pids']); packet=ps[i:i+n+1];loc=packet[1]
            same(len(packet)==n+1 and loc.get(A)==f'{0x7BE90001+len(seen):08X}'
                 and tx(loc).startswith('الموضع: ') and [p.get(A) for p in packet[2:]]==r['pids'][1:],('invalid local packet',k))
            if strict:
                same(tx(loc)=='الموضع: '+labels[k] and [tx(p) for p in packet[2:]]==r['paras'],('local note content drift',k))
                verify_local_prose(r['paras'])
            seen.append(k);text_count+=n-1;i+=n+1
    if strict:same(set(seen)==set(entries),'one or more local explanations missing')
    from wasl_opening_notes import check_notes
    wasl_nodes = set(check_notes(root))
    for child in b:
        if child in wrappers.values() or child in wasl_nodes:continue
        same(all(p.get(A) not in known and tx(p)!=OLD and (tx(p)!=TITLE or p.get(A)==ROW)
                 for p in child.iter(W+'p')),'unmanaged explanation in proof text')
    cells=glossary(root,True)
    same(tx(cells[ROW])==TITLE and tx(cells[ROW_DESCRIPTION])==LOCAL_DESCRIPTION,'glossary does not describe local placement')
    return {'notes':len(seen),'paragraphs':text_count,'placement':'after-unit','units':len(wrappers)}

def relocate_legacy(root,path=REVIEW):
    old=verify_archive(root,path)
    b,entries,labels,plan=owner_plan(root,path)
    arch=find_legacy(b)
    c=arch.find(W+'sdtContent'); source=list(c)[1:]
    before=[c14n(p) for p in b if p is not arch]
    original=[c14n(p) for p in source]
    groups={}; order=[]
    i=0
    while i<len(source):
        k=source[i].get(A); owner,fence=plan[k]
        length=len(entries[k]['pids'])+1
        if owner not in groups:
            parent=E.Element(W+'sdt');pr=E.SubElement(parent,W+'sdtPr')
            E.SubElement(pr,W+'alias',attrs(val='إشارات توضيح البرهان'))
            E.SubElement(pr,W+'tag',attrs(val=LOCAL_TAG+owner))
            groups[owner]=(parent,E.SubElement(parent,W+'sdtContent'))
            b.insert(b.index(fence),parent)
            order.append(owner)
        same(order[-1]==owner,('non-contiguous original owner group',owner,k))
        for node in source[i:i+length]: groups[owner][1].append(node)
        i+=length
    b.remove(arch)
    same(before==[c14n(p) for p in b if p not in {a for a,_ in groups.values()}],'unmanaged content changed during placement')
    same(original==[c14n(x) for owner in order for x in groups[owner][1]],'note XML changed during placement')
    one_text(glossary(root,True)[ROW_DESCRIPTION],LOCAL_DESCRIPTION)
    result=verify_local(root,path)
    same((old['notes'],old['paragraphs'])==(result['notes'],result['paragraphs']),'note inventory changed')
    return result

def publish(root,path=REVIEW):
    b=root.find(W+'body')
    if not (path/'proof-explanation-appendix-index.json').exists():
        return False
    wrappers=local_wrappers(b)
    if wrappers:
        migrate=[]
        for owner,packet,legacy_before in ((Q8_OWNER,Q8_PACKET,Q9_HEADING),(Q9_HEADING,Q9_PACKET,Q10_EDGE)):
            wrapper=wrappers.get(owner)
            if wrapper is not None and (next_node:=wrapper.getnext()) is not None and next_node.get(A)==legacy_before:
                migrate.append((packet,wrapper))
        if migrate:
            verify_local(root,path,allow_legacy_q8=True,allow_legacy_q9=True)
            _,_,_,plan=owner_plan(root,path)
            for packet,wrapper in migrate:plan[packet][1].addprevious(wrapper)
            verify_local(root,path)
            return True
        verify_local(root,path)
        return False
    if find_legacy(b) is None:place(root,path)
    relocate_legacy(root,path)
    return True

def main():
 a=argparse.ArgumentParser();a.add_argument('input',type=Path);a.add_argument('output',type=Path);a.add_argument('--review',type=Path,required=True);a.add_argument('--labels',type=Path);a.add_argument('--report',type=Path,required=True);v=a.parse_args()
 with ZipFile(v.input) as zi:
  root=E.fromstring(zi.read(DOCUMENT),E.XMLParser(huge_tree=True))
  labels=json.loads(v.labels.read_bytes()) if v.labels else None
  r=place(root,v.review,labels)
  if labels is None:
   local=relocate_legacy(root,v.review)
   r.update(local)
  with ZipFile(v.output,'w') as zo:
   for n in zi.infolist():
    zo.writestr(copy(n),E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True) if n.filename==DOCUMENT else zi.read(n.filename))
 same(ZipFile(v.output).testzip() is None,'corrupt package')
 r['sha256']=hashlib.sha256(v.output.read_bytes()).hexdigest()
 v.report.write_text(json.dumps(r,ensure_ascii=False,indent=2)+'\n')
 print(r['note_count'],r['text_paragraphs'],r['inside_main'],r['sha256'])
if __name__=='__main__':main()
