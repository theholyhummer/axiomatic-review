#!/usr/bin/env python3
"""Materialize isolated Q27 second native candidate; no main/current writes."""
from pathlib import Path
from xml.parsers import expat
from lxml import etree as E
from copy import deepcopy
from collections import OrderedDict
import csv, json, hashlib, base64, html, re, zipfile, copy, sys
D=Path(__file__).resolve().parent
ROOT=D.parent
SRC=ROOT/'Q27-WHOLE-REPAIR-PREVIEW.docx'
OUT=D/'Q27-SECOND-NATIVE-PREVIEW.docx'
N={'w':'http://schemas.openxmlformats.org/wordprocessingml/2006/main','w14':'http://schemas.microsoft.com/office/word/2010/wordml'}
W='{'+N['w']+'}'; A='{'+N['w14']+'}paraId'
H=lambda b:hashlib.sha256(b.encode() if isinstance(b,str) else b).hexdigest()
B=lambda b:base64.b64encode(b).decode()
assert H(SRC.read_bytes())=='a9b5fc096a5aae1e451f46913be48512201086d80a4be8f88dbc9fc76ef8f9f3'
def txt(p):return ''.join(p.xpath('.//w:t/text()',namespaces=N))
def canon(p):return E.tostring(p,method='c14n')
def maps(raw):
    parser=expat.ParserCreate(namespace_separator='|');stack=[];paragraphs={};direct=[]
    xp=N['w']+'|'; xa=N['w14']+'|paraId'
    def st(name,attrs):
        idx=parser.CurrentByteIndex
        stack.append((name,idx,attrs.get(xa),len(stack)==2 and stack[-1][0]==xp+'body'))
    def en(name):
        t,i,a,top=stack.pop();assert t==name
        gt=raw.index(b'>',i)
        j=gt+1 if raw[gt-1:gt]==b'/' else raw.index(b'>',parser.CurrentByteIndex)+1
        if t==xp+'p' and a:
            assert a not in paragraphs,a
            paragraphs[a]=(i,j)
        if top:direct.append((i,j))
    parser.StartElementHandler=st;parser.EndElementHandler=en;parser.Parse(raw,True)
    return paragraphs,direct
T=re.compile(rb'(<w:t(?:\s[^<>]*?)?>)([^<>]*)(</w:t>)',re.S)
PPR=re.compile(rb'<w:pPr(?:\s[^<>]*?)?>.*?</w:pPr>',re.S)
with zipfile.ZipFile(SRC) as z:
    raw=z.read('word/document.xml')
    bd,sp=maps(raw)
    doc=E.fromstring(raw);body=doc.find(W+'body');children=list(body)
    assert len(children)==len(sp),(len(children),len(sp))
    ps=doc.xpath('//w:body//w:p',namespaces=N)
    mp={p.get(A):p for p in ps if p.get(A)}
    ix={p.get(A):i for i,p in enumerate(ps) if p.get(A)}
    def idc(p):return p.xpath('descendant-or-self::w:p/@w14:paraId',namespaces=N)
    def frag(i):return raw[slice(*sp[i])]
    def pfrag(a):return raw[slice(*bd[a])]
    rows={}
    for f,n in [('REWRITES.tsv',27),('REMAINING-REWRITES.tsv',42)]:
        q=list(csv.DictReader((D/f).open(encoding='utf-8'),delimiter='\t'));assert len(q)==n
        for r in q:
            a=r['paraId'];assert a not in rows and a in mp
            assert txt(mp[a])==r['before'] and H(r['before'])==r['before_sha256'] and H(r['after'])==r['after_sha256'],a
            assert not mp[a].xpath('.//w:footnoteReference|.//w:endnoteReference|.//w:drawing|.//w:object|.//w:fldChar',namespaces=N),a
            # where supplied, neighbours in TSV refer to immediate original native paragraph
            for k,delta in [('prev_paraId',-1),('next_paraId',1)]:
                if r[k]:
                    assert ps[ix[a]+delta].get(A)==r[k],(a,k,ps[ix[a]+delta].get(A),r[k])
            rows[a]=r
    assert len(rows)==69
    changed={};ops=[]
    for a,r in rows.items():
        old=pfrag(a); matches=list(T.finditer(old))
        assert matches,a
        assert ''.join(html.unescape(m.group(2).decode()) for m in matches)==r['before'],a
        # Multi-run changes here have all text in the first nonempty run. Retain empty runs byte-exact.
        nonempty=[m for m in matches if m.group(2)]
        assert len(nonempty)==1,(a,len(nonempty))
        m=nonempty[0]
        p=old[:m.start(2)]+html.escape(r['after'],quote=False).encode()+old[m.end(2):]
        changed[a]=p
        ops.append(dict(operation_id=r['operation_id'],anchor=a,original_native_position=ix[a],before=r['before'],after=r['after'],before_sha256=r['before_sha256'],after_sha256=r['after_sha256'],before_raw_sha256=H(old),after_text_raw_sha256=H(p),before_raw_b64=B(old),after_text_raw_b64=B(p),prev_id=ps[ix[a]-1].get(A),next_id=ps[ix[a]+1].get(A)))
    # Existing native continuous-Fitch table is the geometry model. Preserve the text run markup,
    # change only pPr in steps whose proof layout is reconstructed. No text-bearing paragraph is cloned/dropped.
    template=children[6443]
    assert E.QName(template).localname=='tbl' and idc(template)==['1295BE44','15B0FEA3','42257514','32094D25']
    assert H(canon(template)) # diagnostic only; exact base SHA already checked
    templrow=template.findall(W+'tr')[1]
    templcells=templrow.findall(W+'tc');assert len(templcells)==2
    blankrail=deepcopy(templcells[0]); assert not idc(blankrail) and not txt(blankrail)
    textcell=deepcopy(templcells[1])
    exemplar=mp['15B0FEA3']
    # For scoped paragraphs clone the native proof-table pPr (same 14pt style); keep each paragraph's
    # run properties, identifiers, text, and all other markup. For root rows centered RTL pPr is native.
    exemplar_raw=pfrag('15B0FEA3')
    scoped_ppr=PPR.search(exemplar_raw).group()
    def getp(a,scoped=False,root=False):
        b=changed.get(a,pfrag(a))
        if scoped:
            assert len(PPR.findall(b))==1,a
            return PPR.sub(lambda m:scoped_ppr,b,count=1)
        if root:
            # root steps already in a table use the same centered pPr, without rail. For previously
            # ordinary paragraphs, the direct step geometry retains spacing and centers RTL.
            m=PPR.search(b); assert m,a
            s=m.group()
            s=re.sub(rb'<w:pageBreakBefore(?:\s[^>]*)?/>',b'',s)
            s=re.sub(rb'<w:pBdr(?:\s[^>]*)?>.*?</w:pBdr>',b'',s,flags=re.S)
            if re.search(rb'<w:jc(?:\s[^>]*)?/>',s):
                s=re.sub(rb'<w:jc(?:\s[^>]*)?/>',b'<w:jc w:val="center"/>',s,count=1)
            else:s=s.replace(b'</w:pPr>',b'<w:jc w:val="center"/></w:pPr>',1)
            if not re.search(rb'<w:bidi(?:\s[^>]*)?/>',s):
                # pPr ordered: bidi precedes spacing and indentation.
                m2=re.search(rb'<w:(?:snapToGrid|spacing|ind)(?:\s|/|>)',s)
                i=m2.start() if m2 else s.index(b'</w:pPr>')
                s=s[:i]+b'<w:bidi w:val="1"/>'+s[i:]
            return b[:m.start()]+s+b[m.end():]
        return b
    def border(cell,name,on):
        b=cell.find(W+'tcPr').find(W+'tcBorders').find(W+name)
        if on:
            b.set(W+'val','single');b.set(W+'sz','5');b.set(W+'color','000000')
        else:
            b.set(W+'val','nil')
            for k in [W+'sz',W+'color',W+'space']: b.attrib.pop(k,None)
    def width(cell,v,span=1):
        pr=cell.find(W+'tcPr');pr.find(W+'tcW').set(W+'w',str(v))
        old=pr.find(W+'gridSpan')
        if old is not None:pr.remove(old)
        if span>1:
            s=E.Element(W+'gridSpan');s.set(W+'val',str(span));pr.insert(1,s)
    # Build a single table with max depth grid; merge unused rail-columns into body-cell on lower-depth
    # rows. Only active rail cells exist. Text cell bottom border applies only to opening assumption row.
    def rail_table(seq):
        # seq = [(anchor, positive active depth, opens_new_scope)]
        md=max(d for _,d,_ in seq); assert min(d for _,d,_ in seq)>=1
        base=deepcopy(template)
        for c in list(base):
            if c.tag==W+'tr':base.remove(c)
        grd=base.find(W+'tblGrid')
        for c in list(grd):grd.remove(c)
        for x in [177]*md+[11987-177*md]:
            c=E.SubElement(grd,W+'gridCol');c.set(W+'w',str(x))
        placeholders={}
        for a,d,opened in seq:
            row=deepcopy(templrow)
            for c in list(row):
                if c.tag==W+'tc':row.remove(c)
            for k in range(d):
                c=deepcopy(blankrail);width(c,177)
                border(c,'right',True);border(c,'bottom',False)
                # line under assumption links to innermost rail. Outer active rails remain vertical.
                if opened and k==d-1:border(c,'bottom',True)
                row.append(c)
            c=deepcopy(textcell);width(c,11987-177*d,md-d+1)
            border(c,'right',False);border(c,'bottom',opened)
            for q in list(c):
                if q.tag!=W+'tcPr':c.remove(q)
            # Placeholder paragraph without attributes allows raw native replacement after serialization.
            token='D2Q27PLACEHOLDER'+a
            q=E.SubElement(c,W+'p');r=E.SubElement(q,W+'r');t=E.SubElement(r,W+'t');t.text=token
            placeholders[b'<w:p><w:r><w:t>'+token.encode()+b'</w:t></w:r></w:p>']=getp(a,scoped=True)
            row.append(c);base.append(row)
        b=E.tostring(base,encoding='utf-8',with_tail=False)
        for k,v in placeholders.items():
            assert b.count(k)==1,k;b=b.replace(k,v,1)
        return b
    assert [idc(children[i]) for i in range(6429,6442)]==[[a] for a in ['094847DC','34F96E75','600F466F','450DF88D','44050619','0FC7D4DC','003DC55B','5CC8E7D5','2272C3ED','27D33264','6C40F141','12743D08','10561D79']]
    s1=[(idc(children[i])[0],1 if i<6435 or i==6441 else 2,i in [6429,6435]) for i in range(6429,6442)]
    s30=[(idc(children[i])[0],2 if i in [6453,6454] else 1,i in [6449,6453]) for i in range(6449,6456)]
    assert idc(children[6459])==[] and len(children[6459].xpath('.//w:drawing',namespaces=N))==2
    assert idc(children[6460])==['27A1ADF7','009B9801'] and idc(children[6461])==[]
    s38=[('36A1EF19',1,True),('7D5E59A3',1,False),('27A1ADF7',1,False),('009B9801',1,False)]
    structural=[
     (6429,6441,rail_table(s1),'steps 1–13: outer occurrence 1–13, nested contrary 7–12, discharge13 at outer depth'),
     (6442,6442,getp('52B55BF6',root=True),'step14 outside outer arbitrary assumption'),
     (6443,6443,rail_table([('1295BE44',1,True),('15B0FEA3',1,False),('42257514',1,False)])+getp('32094D25',root=True),'15–17 scoped; 18 independent clarification; 19 discharge'),
     (6444,6444,getp('29E145DB',root=True),'discharge19 at root'),
     (6445,6445,rail_table([(a,1,j==0) for j,a in enumerate(idc(children[6445]))]),'20–23 scoped; discharge24'),
     (6446,6446,getp('4EF9A9E7',root=True),'discharge24 at root'),
     (6447,6447,rail_table([(a,1,j==0) for j,a in enumerate(idc(children[6447]))]),'25–28 local test; 26–27 independent witness constructed inside test, not inferred from assumption25; discharge29'),
     (6448,6448,getp('741A569E',root=True),'discharge29 at root'),
     (6449,6455,rail_table(s30),'30–36 local case; nested contrary34–35; combined contradiction/discharge36 at outer depth'),
     (6456,6456,getp('22EB4424',root=True),'discharge37 at root'),
     (6457,6461,rail_table(s38),'38–41 linear one scope; removed verbatim obsolete arrow-only and split tables and empty spacer; 40 conditional, 41 contradiction, discharge42'),
     (6462,6462,getp('6C230579',root=True),'discharge42 at root'),
     (6463,6463,rail_table([('1695EC1F',1,True),('10901557',1,False),('028F674D',1,False),('527AAD65',1,False)])+getp('475ACCEA',root=True)+getp('017419F5',root=True),'43–46 scoped; 47 separate independent witness; 48 combines contradiction and discharge at root')
    ]
    covered=set();ed=[]
    for s,e,v,reason in structural:
        lo,hi=sp[s][0],sp[e][1]
        old=raw[lo:hi]
        ids=[a for k in range(s,e+1) for a in idc(children[k])]
        assert not covered.intersection(ids);covered.update(ids)
        ed.append((lo,hi,v,dict(operation_id='D2-Q27-LAYOUT-'+str(s),reason=reason,source_body_indices=[s,e],anchors=ids,before_raw_sha256=H(old),after_raw_sha256=H(v),before_raw_b64=B(old),after_raw_b64=B(v))))
    for a,v in changed.items():
        if a in covered:continue
        lo,hi=bd[a];old=raw[lo:hi]
        ed.append((lo,hi,v,dict(operation_id=rows[a]['operation_id'],reason='exact guarded textual replacement',anchors=[a],before_raw_sha256=H(old),after_raw_sha256=H(v),before_raw_b64=B(old),after_raw_b64=B(v))))
    assert '53037ED3' not in covered|set(rows) and '30E8B657' not in covered|set(rows)
    assert all(sp[6404][0]<=s<e<=sp[6481][1] for s,e,_,_ in ed)
    ed.sort()
    assert all(ed[i][1]<=ed[i+1][0] for i in range(len(ed)-1))
    # Record precise final offsets so inverse does not depend on potentially repeated paragraph bytes.
    cursor=0;pieces=[];delta=0;replay=[]
    for lo,hi,v,rec in ed:
        pieces.extend([raw[cursor:lo],v]);cursor=hi
        rec.update(before_offsets=[lo,hi],after_offsets=[lo+delta,lo+delta+len(v)])
        delta+=len(v)-(hi-lo);replay.append(rec)
    pieces.append(raw[cursor:]);new=b''.join(pieces)
    inv=new
    for rec in reversed(replay):
        lo,hi=rec['after_offsets'];v=inv[lo:hi];assert H(v)==rec['after_raw_sha256']
        inv=inv[:lo]+base64.b64decode(rec['before_raw_b64'])+inv[hi:]
    assert inv==raw
    doc2=E.fromstring(new);p2=doc2.xpath('//w:body//w:p',namespaces=N)
    m2={p.get(A):p for p in p2 if p.get(A)}
    assert len(m2)==len(mp) and [p.get(A) for p in ps if p.get(A)]==[p.get(A) for p in p2 if p.get(A)]
    bd2,sp2=maps(new)
    for a in mp:
        assert txt(m2[a])==(rows[a]['after'] if a in rows else txt(mp[a])),a
        if a not in covered|set(rows):assert pfrag(a)==new[slice(*bd2[a])],a
        assert mp[a].xpath('.//w:footnoteReference/@w:id',namespaces=N)==m2[a].xpath('.//w:footnoteReference/@w:id',namespaces=N),a
    for a in ['53037ED3','30E8B657']:
        assert pfrag(a)==new[slice(*bd2[a])]
    # Native rail geometry and active scopes, manually enumerated from exact proof semantics.
    expected={a:(1 if i<6435 or i==6441 else 2) for i,a in [(i,idc(children[i])[0]) for i in range(6429,6442)]}
    expected.update({a:1 for a in ['1295BE44','15B0FEA3','42257514','4241ABFD','6C6FE30C','1B6630E8','3A6EFD56','5AF7DEB4','72278CC8','7250DC59','232240BD','36A1EF19','7D5E59A3','27A1ADF7','009B9801','1695EC1F','10901557','028F674D','527AAD65']})
    expected.update({a:d for a,d,_ in s30})
    roots=['52B55BF6','32094D25','29E145DB','4EF9A9E7','741A569E','22EB4424','6C230579','475ACCEA','017419F5','30E8B657']
    for a,d in expected.items():
        p=m2[a];tr=p.getparent().getparent();assert tr.tag==W+'tr',a
        cells=tr.findall(W+'tc');assert len(cells)==d+1,(a,len(cells),d)
        assert all(not idc(c) and not txt(c) and c.find(W+'tcPr').find(W+'tcBorders').find(W+'right').get(W+'val')=='single' for c in cells[:-1]),a
        assert p.find(W+'pPr').find(W+'jc').get(W+'val')=='center',a
    for a in roots:
        assert m2[a].getparent().tag==W+'body',a
    # All non-layout note XML and exact previous title remain unchanged.
    note_raw=z.read('word/footnotes.xml');fr=E.fromstring(note_raw)
    note=fr.xpath('//w:footnote[@w:id="233"]',namespaces=N)[0]
    assert mp['53037ED3'].xpath('.//w:footnoteReference/@w:id',namespaces=N)==['233']
    assert all(x in m2 for x in rows)
    with zipfile.ZipFile(OUT,'w') as dst:
        dst.comment=z.comment
        for info in z.infolist():dst.writestr(copy.copy(info),new if info.filename=='word/document.xml' else z.read(info.filename))
    with zipfile.ZipFile(OUT) as dst:
        assert dst.testzip() is None
        assert [x for x in z.namelist() if z.read(x)!=dst.read(x)]==['word/document.xml']
        assert dst.read('word/footnotes.xml')==note_raw
    # Entire actual Q27, including heading, adjacent signal, and separate note 233, before and after.
    scope=[a for k in range(6401,6482) for a in idc(children[k])]
    inputs=[]; coverage=[]
    for a in scope:
        before,after=txt(mp[a]),txt(m2[a])
        coverage.append(dict(anchor=a,before=before,after=after,before_sha256=H(before),after_sha256=H(after),choice='replaced' if a in rows else ('layout' if a in covered else 'preserved')))
        if before.strip():inputs.append(dict(anchor=a,version='before',text=before))
        if after.strip():inputs.append(dict(anchor=a,version='after',text=after))
    nt=txt(note)
    inputs.extend([dict(anchor='footnote-233',version='before',text=nt),dict(anchor='footnote-233',version='after',text=nt)])
    sources=['6FC91D03','6FC91D04','1E1140A3','003D1730','643150BE','26F017CD','11FCDB21','2C6F47DF','6E8F18E1','5990DD9B','7A25700A','3BAE6E32','6C677CB7','02BA5B1D','7D472F15','3653EF07','7623C847','4DA11BCA','71706690','38EC51D2','0A841B1C','0E8816D9','2C35D110']
    downstream=['451C4481','0479C9D0','661C021E','1D43E801']
    guards=[]
    for a in sources+downstream:
        assert a in mp and pfrag(a)==new[slice(*bd2[a])],a
        t=txt(mp[a]);guards.append(dict(anchor=a,role='downstream-only' if a in downstream else 'operative-source',text=t,sha256=H(t),raw_sha256=H(pfrag(a)),position=ix[a]))
        if a in sources and t.strip():inputs.append(dict(anchor=a,version='operative_source',text=t))
    def dump(name,obj):(D/name).write_text(json.dumps(obj,ensure_ascii=False,indent=2),encoding='utf-8')
    dump('SECOND-MODELS-INPUT.json',inputs)
    dump('SECOND-COVERAGE.json',coverage)
    dump('SECOND-NATIVE-RECEIPT.json',dict(status='isolated native candidate; no adoption or scientific closure',base_sha256=H(SRC.read_bytes()),actual_sha256=H(OUT.read_bytes()),operations=ops,layout_and_text_raw_replay=replay,exact_raw_inverse=True,all_original_ids_order=True,all_non_scope_raw_paragraphs_unchanged=True,non_document_zip_parts_unchanged=True,note233_text=nt,note233_sha256=H(nt),title_terminal_raw_exact=True,source_guards=guards,Fitch={'active_depth':expected,'root_steps':roots,'temporary_scope_count':9,'unclosed':[],'crossed':[],'discharges':['13','14','19','24','29','36','37','42','48'],'note':'combined contradiction/discharge in 36,48 outside discharged scope; projected visual examination still required'}))
    print('NATIVE',H(OUT.read_bytes()),'text',len(rows),'layout',len(structural),'coverage',len(coverage),'model rows',len(inputs),'inverse',True,flush=True)
# Isolated projection for render. Do not use projection as manuscript; original note 233 remapped only in projection.
with zipfile.ZipFile(OUT) as z:
    doc=E.fromstring(z.read('word/document.xml'));body=doc.find(W+'body')
    a=doc.xpath('//w:p[@w14:paraId="0506053C"]',namespaces=N)[0];b=doc.xpath('//w:p[@w14:paraId="77E904C5"]',namespaces=N)[0]
    while a.getparent()!=body:a=a.getparent()
    while b.getparent()!=body:b=b.getparent()
    start=body.index(a);end=body.index(b);ch=list(body);keep=set(ch[max(0,start-1):min(len(ch),end+2)]);assert ch[-1].tag==W+'sectPr';keep.add(ch[-1])
    for c in ch:
        if c not in keep:body.remove(c)
    refs=doc.xpath('//w:footnoteReference',namespaces=N);ids=[p.get(W+'id') for p in refs]
    fr=E.fromstring(z.read('word/footnotes.xml'));mapping={v:str(i+1) for i,v in enumerate(dict.fromkeys(ids))}
    for p in list(fr):
        i=p.get(W+'id')
        if i in mapping:p.set(W+'id',mapping[i])
        elif int(i)>0:fr.remove(p)
    for p in refs:p.set(W+'id',mapping[p.get(W+'id')])
    with zipfile.ZipFile(D/'SECOND-PROJECTION.docx','w') as dst:
        for info in z.infolist():
            dst.writestr(copy.copy(info),E.tostring(doc,encoding='utf-8',xml_declaration=True,standalone=True) if info.filename=='word/document.xml' else E.tostring(fr,encoding='utf-8',xml_declaration=True,standalone=True) if info.filename=='word/footnotes.xml' else z.read(info.filename))
    print('PROJECTION source notes',ids,'body children',len(body))
