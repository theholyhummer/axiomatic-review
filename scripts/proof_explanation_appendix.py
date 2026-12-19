"""Release-only placement of proof explanations in a back-matter appendix."""
import argparse,hashlib,json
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
          'before':s['before'],'label':label,'paras':s['paras']}
 s=json.loads((path/'w35-proof-signal-cites.json').read_bytes())['sections'][0]
 yield {'id':'78803500','pids':['78803500','78803501'],'before':s['before'],
        'label':'الوصل ٣٥، القسم الرابع','paras':s['paras']}
def find_contents(body):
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

def verify_archive(root,path=REVIEW,strict=True):
    b=root.find(W+'body'); archive=find_contents(b)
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
    archive=find_contents(b)
    if archive is None:return False
    verify_archive(root,path,strict=False)
    b.remove(archive)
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
def publish(root,path=REVIEW):
    b=root.find(W+'body')
    if not (path/'proof-explanation-appendix-index.json').exists():
        return False
    if find_contents(b) is not None:
        verify_archive(root,path)
        return False
    place(root,path)
    return True

def main():
 a=argparse.ArgumentParser();a.add_argument('input',type=Path);a.add_argument('output',type=Path);a.add_argument('--review',type=Path,required=True);a.add_argument('--labels',type=Path);a.add_argument('--report',type=Path,required=True);v=a.parse_args()
 with ZipFile(v.input) as zi:
  root=E.fromstring(zi.read(DOCUMENT),E.XMLParser(huge_tree=True))
  r=place(root,v.review,json.loads(v.labels.read_bytes()) if v.labels else None)
  with ZipFile(v.output,'w') as zo:
   for n in zi.infolist():
    zo.writestr(copy(n),E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True) if n.filename==DOCUMENT else zi.read(n.filename))
 same(ZipFile(v.output).testzip() is None,'corrupt package')
 r['sha256']=hashlib.sha256(v.output.read_bytes()).hexdigest()
 v.report.write_text(json.dumps(r,ensure_ascii=False,indent=2)+'\n')
 print(r['note_count'],r['text_paragraphs'],r['inside_main'],r['sha256'])
if __name__=='__main__':main()
