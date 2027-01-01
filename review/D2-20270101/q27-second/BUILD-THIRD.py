#!/usr/bin/env python3
"""Q27 V3 exact-text/geometry repair. Isolated output, exact reversible XML ledger."""
from pathlib import Path
from lxml import etree as E
from xml.parsers import expat
import csv,json,hashlib,base64,html,re,zipfile,copy,sys
D=Path(__file__).resolve().parent
SRC=D/'Q27-SECOND-NATIVE-PREVIEW.docx'
O=D/'third'
O.mkdir(exist_ok=True)
OUT=O/'Q27-THIRD-NATIVE-PREVIEW.docx'
N={'w':'http://schemas.openxmlformats.org/wordprocessingml/2006/main','w14':'http://schemas.microsoft.com/office/word/2010/wordml'}
W='{'+N['w']+'}';A='{'+N['w14']+'}paraId'
H=lambda x:hashlib.sha256(x.encode() if isinstance(x,str) else x).hexdigest()
B=lambda x:base64.b64encode(x).decode()
def txt(p):return ''.join(p.xpath('.//w:t/text()',namespaces=N))
def bounds(raw):
    p=expat.ParserCreate(namespace_separator='|');st=[];m={}
    def s(n,a):
        if n==N['w']+'|p':st.append((a.get(N['w14']+'|paraId'),p.CurrentByteIndex))
    def e(n):
        if n==N['w']+'|p':
            a,i=st.pop()
            if a:
                gt=raw.index(b'>',i)
                j=gt+1 if raw[gt-1:gt]==b'/' else raw.index(b'>',p.CurrentByteIndex)+1
                assert a not in m;m[a]=(i,j)
    p.StartElementHandler=s;p.EndElementHandler=e;p.Parse(raw,True);return m
T=re.compile(rb'(<w:t(?:\s[^<>]*?)?>)([^<>]*)(</w:t>)',re.S)
assert H(SRC.read_bytes())=='38fad0c99d1df610c7f9b10c2078b3db03ba222f14323059e8ad15e215a3f686'
rows=list(csv.DictReader((D/'THIRD.tsv').open(encoding='utf-8'),delimiter='\t'));assert len(rows)==17 and len({x['paraId'] for x in rows})==17
a46=next(x for x in rows if x['paraId']=='527AAD65')
assert a46['before_sha256']=='1b9025daef5fd9b7f7319a5dc541e8af3a244c9e881807cffb652fc1ac28d794'
assert a46['after_sha256']=='6ae6abecff85c88150bc1b2473665b43b5c1aa96df2a1195f488629519bfe638'
oldreceipt=json.loads((D/'SECOND-NATIVE-RECEIPT.json').read_text())
assert oldreceipt['actual_sha256']==H(SRC.read_bytes())
with zipfile.ZipFile(SRC) as z:
 raw=z.read('word/document.xml'); bd=bounds(raw);doc=E.fromstring(raw);ps=doc.xpath('//w:body//w:p',namespaces=N);mp={p.get(A):p for p in ps if p.get(A)};ix={p.get(A):i for i,p in enumerate(ps) if p.get(A)};ed=[]
 for r in rows:
  a=r['paraId'];p=mp[a];assert txt(p)==r['before'] and H(r['before'])==r['before_sha256'] and H(r['after'])==r['after_sha256'],a
  assert (ps[ix[a]-1].get(A) or '')==r['prev_paraId'] and (ps[ix[a]+1].get(A) or '')==r['next_paraId'],a
  assert not p.xpath('.//w:footnoteReference|.//w:endnoteReference|.//w:drawing|.//w:object|.//w:fldChar',namespaces=N),a
  lo,hi=bd[a];old=raw[lo:hi];m=[m for m in T.finditer(old) if m.group(2)];assert len(m)==1,a;m=m[0]
  assert html.unescape(m.group(2).decode())==r['before'],a
  v=old[:m.start(2)]+html.escape(r['after'],quote=False).encode()+old[m.end(2):]
  ed.append((lo,hi,v,dict(operation_id=r['operation_id'],anchor=a,before=r['before'],after=r['after'],before_text_sha256=r['before_sha256'],after_text_sha256=r['after_sha256'],source_position=ix[a],prev_id=r['prev_paraId'],next_id=r['next_paraId'])))
 # Proof heading page3 followed by only first row in previously inspected projection. Native page break
 # before heading and keep-with-next prevents separation of heading from the first multi-row scope.
 a='33DB90A1';lo,hi=bd[a];old=raw[lo:hi];assert txt(mp[a])=='البرهان:' and b'<w:pageBreakBefore' not in old and b'<w:keepNext' not in old
 m=re.search(rb'<w:pStyle(?:\s[^<>]*?)?/>',old);assert m
 v=old[:m.end()]+b'<w:keepNext/><w:pageBreakBefore/>'+old[m.end():]
 ed.append((lo,hi,v,dict(operation_id='D2-Q27-THIRD-LAYOUT-33DB90A1',anchor=a,before=txt(mp[a]),after=txt(mp[a]),before_text_sha256=H(txt(mp[a])),after_text_sha256=H(txt(mp[a])),source_position=ix[a],prev_id=ps[ix[a]-1].get(A),next_id=ps[ix[a]+1].get(A),reason='Proof heading starts a new page and is kept with first scoped row.')))
 ed.sort();assert all(ed[i][1]<=ed[i+1][0] for i in range(len(ed)-1))
 cur=0;delta=0;pieces=[];replay=[]
 for lo,hi,v,r in ed:
  b=raw[lo:hi];r.update(before_raw_sha256=H(b),after_raw_sha256=H(v),before_raw_b64=B(b),after_raw_b64=B(v),before_offsets=[lo,hi],after_offsets=[lo+delta,lo+delta+len(v)])
  delta+=len(v)-(hi-lo);pieces.extend([raw[cur:lo],v]);cur=hi;replay.append(r)
 pieces.append(raw[cur:]);new=b''.join(pieces)
 inv=new
 for r in reversed(replay):
  lo,hi=r['after_offsets'];assert H(inv[lo:hi])==r['after_raw_sha256'];inv=inv[:lo]+base64.b64decode(r['before_raw_b64'])+inv[hi:]
 assert inv==raw
 doc2=E.fromstring(new);ps2=doc2.xpath('//w:body//w:p',namespaces=N);mp2={p.get(A):p for p in ps2 if p.get(A)};bd2=bounds(new)
 assert len(ps)==len(ps2) and [p.get(A) for p in ps]==[p.get(A) for p in ps2]
 targets={r['anchor']:r for r in replay}
 for a,p in mp.items():
  if a not in targets:assert raw[slice(*bd[a])]==new[slice(*bd2[a])],a
  assert txt(mp2[a])==(targets[a]['after'] if a in targets else txt(p)),a
  assert p.xpath('.//w:footnoteReference/@w:id',namespaces=N)==mp2[a].xpath('.//w:footnoteReference/@w:id',namespaces=N),a
 for a in ['53037ED3','30E8B657']:
  assert raw[slice(*bd[a])]==new[slice(*bd2[a])]
 assert mp['53037ED3'].xpath('.//w:footnoteReference/@w:id',namespaces=N)==['233']
 # Same verified Fitch geometry and source locks; no table or row changes in this revision.
 for a,d in oldreceipt['Fitch']['active_depth'].items():
  assert len(mp2[a].getparent().getparent().findall(W+'tc'))==d+1,(a,d)
 for a in oldreceipt['Fitch']['root_steps']:assert mp2[a].getparent().tag==W+'body',a
 guards=oldreceipt['source_guards'];assert len(guards)==27
 for g in guards:
  a=g['anchor'];assert txt(mp2[a])==g['text'] and H(txt(mp2[a]))==g['sha256'] and H(new[slice(*bd2[a])])==g['raw_sha256'],a
 assert sum(g['role']=='operative-source' for g in guards)==23
 assert sum(g['role']=='downstream-only' for g in guards)==4
 note_raw=z.read('word/footnotes.xml');note=E.fromstring(note_raw).xpath('//w:footnote[@w:id="233"]',namespaces=N)[0];nt=txt(note)
 assert nt==oldreceipt['note233_text']
 def dump(name,obj):(O/name).write_text(json.dumps(obj,ensure_ascii=False,indent=2),encoding='utf-8')
 with zipfile.ZipFile(OUT,'w') as dst:
  dst.comment=z.comment
  for i in z.infolist():dst.writestr(copy.copy(i),new if i.filename=='word/document.xml' else z.read(i.filename))
 with zipfile.ZipFile(OUT) as dst:
  assert dst.testzip() is None
  assert [x for x in z.namelist() if z.read(x)!=dst.read(x)]==['word/document.xml']
  assert dst.read('word/footnotes.xml')==note_raw
 # exact same whole candidate scope as V2, all before/after body and note plus source rows
 cov=json.loads((D/'SECOND-COVERAGE.json').read_text());inputs=[];cv=[]
 for g in cov:
  a=g['anchor'];b=txt(mp[a]);v=txt(mp2[a]);assert b==g['after'],a
  cv.append(dict(anchor=a,before=b,after=v,before_sha256=H(b),after_sha256=H(v),choice='modified' if a in targets else 'preserved'))
  if b.strip():inputs.append(dict(anchor=a,version='before',text=b))
  if v.strip():inputs.append(dict(anchor=a,version='after',text=v))
 inputs.extend([dict(anchor='footnote-233',version='before',text=nt),dict(anchor='footnote-233',version='after',text=nt)])
 for g in guards:
  if g['role']=='operative-source' and g['text'].strip():inputs.append(dict(anchor=g['anchor'],version='operative_source',text=g['text']))
 dump('THIRD-COVERAGE.json',cv);dump('THIRD-MODELS-INPUT.json',inputs)
 dump('THIRD-NATIVE-RECEIPT.json',dict(status='isolated V3 candidate, no adoption/no closure',base_sha256=H(SRC.read_bytes()),actual_sha256=H(OUT.read_bytes()),operations=replay,exact_raw_inverse=True,all_paragraph_ids_order_exact=True,all_non_target_raw_paragraphs_exact=True,title_terminal_raw_exact=True,note233_text=nt,note233_sha256=H(nt),source_guards=guards,Fitch=oldreceipt['Fitch'],non_document_parts_exact=True,operative_change_527AAD65='Q15 t6 and step13 (2C6F47DF,7A25700A), actual true external attribution only; t6* local name of the relation in that rank, no m4 reliance',style_read={'kant_reference_rows':[455,667,709,964],'method':'actual extracted Kant rows, no historical attribution added to manuscript'}))
 print('NATIVE',H(OUT.read_bytes()),'text',len(rows),'layout',1,'model_rows',len(inputs),flush=True)
with zipfile.ZipFile(OUT) as z:
 doc=E.fromstring(z.read('word/document.xml'));body=doc.find(W+'body')
 a=doc.xpath('//w:p[@w14:paraId="0506053C"]',namespaces=N)[0];b=doc.xpath('//w:p[@w14:paraId="77E904C5"]',namespaces=N)[0]
 while a.getparent()!=body:a=a.getparent()
 while b.getparent()!=body:b=b.getparent()
 start,end=body.index(a),body.index(b);ch=list(body);keep=set(ch[max(0,start-1):min(len(ch),end+2)]);assert ch[-1].tag==W+'sectPr';keep.add(ch[-1])
 for c in ch:
  if c not in keep:body.remove(c)
 refs=doc.xpath('//w:footnoteReference',namespaces=N);ids=[p.get(W+'id') for p in refs]
 fr=E.fromstring(z.read('word/footnotes.xml'));mapping={v:str(i+1) for i,v in enumerate(dict.fromkeys(ids))}
 for p in list(fr):
  i=p.get(W+'id')
  if i in mapping:p.set(W+'id',mapping[i])
  elif int(i)>0:fr.remove(p)
 for p in refs:p.set(W+'id',mapping[p.get(W+'id')])
 with zipfile.ZipFile(O/'THIRD-PROJECTION.docx','w') as dst:
  for info in z.infolist():
   dst.writestr(copy.copy(info),E.tostring(doc,encoding='utf-8',xml_declaration=True,standalone=True) if info.filename=='word/document.xml' else E.tostring(fr,encoding='utf-8',xml_declaration=True,standalone=True) if info.filename=='word/footnotes.xml' else z.read(info.filename))
 print('PROJECTION source notes',ids,'body children',len(body))
