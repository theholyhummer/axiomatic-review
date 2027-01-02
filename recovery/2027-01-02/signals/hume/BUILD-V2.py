#!/usr/bin/env python
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
from xml.parsers import expat
from copy import deepcopy,copy
import json,hashlib,base64,re
D=Path(__file__).resolve().parent
R=D.parents[1]
SRC=R/'D2-recovered/01-CURRENT-WORKING-WORD.docx'
OUT=D/'HUME-NATIVE-V2-PREVIEW.docx'
N={'w':'http://schemas.openxmlformats.org/wordprocessingml/2006/main','w14':'http://schemas.microsoft.com/office/word/2010/wordml'}
W='{'+N['w']+'}'; A='{'+N['w14']+'}paraId'; T='{'+N['w14']+'}textId'
H=lambda b:hashlib.sha256(b.encode() if isinstance(b,str) else b).hexdigest()
B=lambda b:base64.b64encode(b).decode()
def text(p):return ''.join(p.xpath('.//w:t/text()',namespaces=N))
def c14(p):return E.tostring(p,method='c14n')
def bounds(raw):
 p=expat.ParserCreate(namespace_separator='|');st=[];out={}
 def start(n,a):
  if n==N['w']+'|p':st.append((a.get(N['w14']+'|paraId'),p.CurrentByteIndex))
 def end(n):
  if n!=N['w']+'|p':return
  a,i=st.pop();j=p.CurrentByteIndex
  if a is not None:
   assert a not in out
   out[a]=(i,raw.index(b'>',j)+1 if raw[j:j+2]==b'</' else j)
 p.StartElementHandler=start;p.EndElementHandler=end;p.Parse(raw,True);return out
assert H(SRC.read_bytes())=='f68e3bca4bc386e00f6d99c573c2f9a7b3238db318b46ed2af9f88ae6222003a'
draft=json.load(open(D/'DRAFT-HUME.json'))
with ZipFile(SRC) as z:
 raw=z.read('word/document.xml'); fr=z.read('word/footnotes.xml'); dom=E.fromstring(raw); fd=E.fromstring(fr)
 ps=dom.xpath('//w:body//w:p',namespaces=N); M={p.get(A):p for p in ps if p.get(A)}
 idx={p.get(A):i for i,p in enumerate(ps) if p.get(A)};bd=bounds(raw)
 assert M['6C1E0260'].getparent().tag==W+'body'
 assert 'القسم الرابع' in text(M['6C1E0260'])
 assert idx['77E90286']<idx['6C1E0260']
 samples={'heading':'77E90520','body':'74327540','subheading':'105FEB66','premise':'74327540','definition':'0DD4FE03','step':'76D00A11','result':'1BF9E020','appendix':'239E606B','classification':'D2C31001','objection':'0DE5C184','reply':'423D93DC','rail':'3CB877EE'}
 refs=dom.xpath('//w:footnoteReference',namespaces=N); refids={x.get(W+'id') for x in refs}
 note_template=fd.xpath('//w:footnote[@w:id="1"]',namespaces=N)[0]
 ref_template=deepcopy(refs[0].getparent())
 for k in ('ascii','hAnsi','eastAsia','cs'):ref_template.find(W+'rPr').find(W+'rFonts').set(W+k,'Amiri')
 for k in ('sz','szCs'):ref_template.find(W+'rPr').find(W+k).set(W+'val','23')
 rows=[]
 for row in draft['body']:
  a,t=row['anchor'],row['text'];assert a not in M
  step=re.match(r'^([٠-٩]+) ',t)
  k='heading' if a.endswith('001') else 'subheading' if a[-3:] in ['006','00C','00F','030'] else 'appendix' if a.endswith('022') else 'classification' if a[-3:] in ['035','036'] else 'premise' if re.match(r'^م[٠-٩] ',t) else 'definition' if re.match(r'^ت[٠-٩]',t) else 'result' if t.startswith('النتيجة') else 'objection' if t.startswith('اعتراض') else 'step' if step else 'body'
  p=deepcopy(M[samples[k]]);p.set(A,a);p.set(T,a)
  for x in list(p):
   if x.tag!=W+'pPr':p.remove(x)
  pp=p.find(W+'pPr')
  for x in list(pp):
   if x.tag in (W+'pBdr',W+'pageBreakBefore',W+'numPr'):pp.remove(x)
  run=E.SubElement(p,W+'r');pr=M[samples[k]].find(W+'r').find(W+'rPr')
  if pr is not None:run.append(deepcopy(pr))
  E.SubElement(run,W+'t').text=t
  for no in draft['notes']:
   if no['ref_anchor']==a:
    ref=deepcopy(ref_template);ref.find(W+'footnoteReference').set(W+'id',str(no['note_id']));p.append(ref)
  row.update(kind=k,p=p,text_sha256=H(t))
  rows.append(row)
 # Native Fitch rails exactly around multi-paragraph assumptions.
 nodes=[x['p'] for x in rows]
 for scope in [['D2B14013','D2B14014'],['D2B1402C','D2B1402D','D2B1402E']]:
  indices=[next(i for i,p in enumerate(nodes) if p.get(A)==a) for a in scope]
  assert indices==list(range(indices[0],indices[0]+len(scope)))
  table=deepcopy(M['3CB877EE'].getparent().getparent().getparent());trows=table.findall(W+'tr')
  for tr in trows:table.remove(tr)
  for j,i in enumerate(indices):
   tr=deepcopy(trows[0 if j==0 else 1]);content=None
   for tc in tr.findall(W+'tc'):
    for p in tc.findall(W+'p'):
     if p.get(A):content=tc;tc.remove(p);break
   assert content is not None
   p=nodes[i];content.append(p)
   for x in tr.xpath('.//w:p',namespaces=N):
    if x is not p:x.attrib.pop(A,None);x.attrib.pop(T,None)
   table.append(tr)
  nodes[indices[0]:indices[-1]+1]=[table]
 fragment=b''.join(E.tostring(p,encoding='UTF-8',with_tail=False) for p in nodes)
 pos=bd['6C1E0260'][0]; new=raw[:pos]+fragment+raw[pos:];assert new.replace(fragment,b'',1)==raw
 fns=[]
 for no in draft['notes']:
  assert str(no['note_id']) not in refids
  fn=deepcopy(note_template);fn.set(W+'id',str(no['note_id']));p=fn.find(W+'p');p.set(A,no['anchor']);p.set(T,no['anchor']);runs=p.findall(W+'r')
  p.remove(runs[1]);runs[2].find(W+'t').text=no['text'];rpr=runs[2].find(W+'rPr');rt=rpr.find(W+'rtl')
  if rt is not None:rpr.remove(rt)
  pp=p.find(W+'pPr');bi=pp.find(W+'bidi')
  if bi is not None:pp.remove(bi)
  pp.find(W+'jc').set(W+'val','left')
  fns.append(fn)
 ffrag=b''.join(E.tostring(x,encoding='UTF-8',with_tail=False) for x in fns)
 at=fr.rindex(b'</w:footnotes>');newf=fr[:at]+ffrag+fr[at:];assert newf.replace(ffrag,b'',1)==fr
 dm=E.fromstring(new); nm={p.get(A):p for p in dm.xpath('//w:body//w:p',namespaces=N) if p.get(A)}; nb=bounds(new)
 assert len(nm)==len(M)+len(rows)
 assert list(nm.keys())[:idx['6C1E0260']]!=[] # exact original order follows
 assert [k for k in nm if k in M]==list(M)
 assert all(raw[slice(*bd[k])]==new[slice(*nb[k])] for k in M)
 for r in rows:
  k=r['anchor'];assert text(nm[k])==r['text'];r.pop('p');r['raw_sha256']=H(new[slice(*nb[k])]);r['c14n_sha256']=H(c14(nm[k]))
 locks=[]
 for a in ['77E90286','6C1E0260','6FC91D03','6FC91D04','6FC91D05','3EC7FC58','7E2A1E98']:
  locks.append(dict(anchor=a,text=text(M[a]),text_sha256=H(text(M[a])),raw_sha256=H(raw[slice(*bd[a])]),c14n_sha256=H(c14(M[a]))))
 with ZipFile(OUT,'w') as nz:
  for inf in z.infolist():nz.writestr(copy(inf),new if inf.filename=='word/document.xml' else newf if inf.filename=='word/footnotes.xml' else z.read(inf.filename))
 with ZipFile(OUT) as nz:
  assert nz.testzip() is None
  assert all(nz.read(inf.filename)==z.read(inf.filename) for inf in z.infolist() if inf.filename not in ('word/document.xml','word/footnotes.xml'))
 # projection same exact inserted fragments and new notes
 b=dm.find(W+'body');sect=deepcopy(b.find(W+'sectPr'))
 for node in list(b):b.remove(node)
 f=E.fromstring(b'<w:body xmlns:w="'+N['w'].encode()+b'">'+fragment+b'</w:body>')
 for node in list(f):b.append(node)
 b.append(sect)
 # Keep native parts untouched, but sequentially remap projection notes.
 prf=E.fromstring(newf);mapping={str(n['note_id']):str(i) for i,n in enumerate(draft['notes'],1)}
 for x in list(prf):
  k=x.get(W+'id')
  if k in mapping:x.set(W+'id',mapping[k])
  elif int(k)>0:prf.remove(x)
 for x in dm.xpath('//w:footnoteReference',namespaces=N):x.set(W+'id',mapping[x.get(W+'id')])
 projected_notes=E.tostring(prf,encoding='UTF-8',xml_declaration=True,standalone=True)
 projection=D/'HUME-V2-PROJECTION.docx'
 with ZipFile(projection,'w') as nz:
  for inf in z.infolist():nz.writestr(copy(inf),E.tostring(dm,encoding='UTF-8',xml_declaration=True,standalone=True) if inf.filename=='word/document.xml' else projected_notes if inf.filename=='word/footnotes.xml' else z.read(inf.filename))
 rec={'status':'partial historical recovery plus reauthored objections; not exact V4; fresh review pending','base_sha256':H(SRC.read_bytes()),'candidate_sha256':H(OUT.read_bytes()),'insertion_before':'6C1E0260','preceding_sdt_tail':'77E90286','fragment_sha256':H(fragment),'fragment_b64':B(fragment),'footnotes_fragment_sha256':H(ffrag),'footnotes_fragment_b64':B(ffrag),'raw_exact_inverse':True,'original_anchor_count':len(M),'candidate_anchor_count':len(nm),'new_rows':rows,'notes':draft['notes'],'source_locks':locks,'projection_sha256':H(projection.read_bytes())}
 (D/'NATIVE-V2-RECEIPT.json').write_text(json.dumps(rec,ensure_ascii=False,indent=2))
 (D/'models-input.json').write_text(json.dumps([{'anchor':r['anchor'],'version':'after','text':r['text']} for r in rows+draft['notes']],ensure_ascii=False,indent=2))
 print(rec['candidate_sha256'],len(rows),len(draft['notes']),rec['fragment_sha256'])
