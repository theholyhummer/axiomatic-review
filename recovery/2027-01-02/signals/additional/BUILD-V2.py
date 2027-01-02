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
OUT=D/'ADDITIONAL-NATIVE-V2-PREVIEW.docx'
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
with ZipFile(SRC) as z:
 raw=z.read('word/document.xml');dom=E.fromstring(raw);ps=dom.xpath('//w:body//w:p',namespaces=N);M={p.get(A):p for p in ps if p.get(A)};bd=bounds(raw)
 samples={'heading':'77E90520','body':'74327540','subheading':'105FEB66','premise':'74327540','step':'76D00A11','result':'1BF9E020'}
 patches=[];allrows=[];altered=raw
 for q,prior,boundary,guards in [
 (17,'77E902E6','71CE1829',['2BDCBC6C','4E35360D','5C5D262A','77E902E4','77E902E5','77E902E6','690C112C']),
 (25,'77E90485','6B5AFD04',['6E795465','5ADFF510','5CC94B84','71706690','77E90484','77E90485','1E71DE95'])]:
  rows=[];nodes=[]
  for i,t in enumerate((D/f'Q{q}.txt').read_text().splitlines(),1):
   a=f'D2A{q:02d}{i:03X}';assert a not in M
   k='heading' if i==1 else 'subheading' if t in ('المقدمات المثبتة','البرهان') else 'premise' if re.match(r'^م[٠-٩] ',t) else 'step' if re.match(r'^[٠-٩]+ ',t) else 'result' if t.startswith('النتيجة') else 'body'
   p=deepcopy(M[samples[k]]);p.set(A,a);p.set(T,a)
   for child in list(p):
    if child.tag!=W+'pPr':p.remove(child)
   pp=p.find(W+'pPr')
   for x in list(pp):
    if x.tag in (W+'pBdr',W+'numPr',W+'pageBreakBefore'):pp.remove(x)
   r=E.SubElement(p,W+'r');pr=M[samples[k]].find(W+'r').find(W+'rPr')
   if pr is not None:r.append(deepcopy(pr))
   E.SubElement(r,W+'t').text=t;nodes.append(p)
   rows.append(dict(anchor=a,text=t,text_sha256=H(t),kind=k))
  # Native Fitch table for assumption and derived contradiction; discharge root.
  pair=(4,5) if q==17 else (5,6)
  ids=[j for j,r in enumerate(rows) if re.match(r'^[٠-٩]+ ',r['text']) and int(r['text'].split()[0].translate(str.maketrans('٠١٢٣٤٥٦٧٨٩','0123456789'))) in pair]
  assert len(ids)==2 and ids[1]==ids[0]+1
  template=M['3CB877EE'].getparent().getparent().getparent();table=deepcopy(template)
  trows=table.findall(W+'tr')
  for tr in trows:table.remove(tr)
  for j,i in enumerate(ids):
   tr=deepcopy(trows[0 if j==0 else 1]);cells=tr.findall(W+'tc');content=None
   for tc in cells:
    for p in tc.findall(W+'p'):
     if p.get(A):content=tc;tc.remove(p);break
   assert content is not None
   p=nodes[i];content.append(p)
   for x in tr.xpath('.//w:p',namespaces=N):
    if x is not p:x.attrib.pop(A,None);x.attrib.pop(T,None)
   table.append(tr)
  nodes[ids[0]:ids[1]+1]=[table]
  frag=b''.join(E.tostring(p,encoding='UTF-8',with_tail=False) for p in nodes)
  assert M[boundary].getparent().tag==W+'body'
  mark=raw[slice(*bd[boundary])];assert altered.count(mark)==1
  place=altered.index(mark);altered=altered[:place]+frag+altered[place:]
  locks=[dict(anchor=a,text=text(M[a]),text_sha256=H(text(M[a])),raw_sha256=H(raw[slice(*bd[a])]),c14n_sha256=H(c14(M[a]))) for a in guards+[boundary]]
  patches.append(dict(q=q,prior_sdt_tail=prior,insertion_before=boundary,fragment_b64=B(frag),fragment_sha256=H(frag),rows=rows,source_locks=locks));allrows+=rows
 inverse=altered
 for p in patches:inverse=inverse.replace(base64.b64decode(p['fragment_b64']),b'',1)
 assert inverse==raw
 dm=E.fromstring(altered);nm={p.get(A):p for p in dm.xpath('//w:body//w:p',namespaces=N) if p.get(A)};nb=bounds(altered)
 assert len(nm)==len(M)+len(allrows)
 assert [k for k in nm if k in M]==list(M)
 assert all(raw[slice(*bd[k])]==altered[slice(*nb[k])] for k in M)
 for r in allrows:
  a=r['anchor'];assert text(nm[a])==r['text'];r.update(raw_sha256=H(altered[slice(*nb[a])]),c14n_sha256=H(c14(nm[a])))
 with ZipFile(OUT,'w') as nz:
  for inf in z.infolist():nz.writestr(copy(inf),altered if inf.filename=='word/document.xml' else z.read(inf.filename))
 with ZipFile(OUT) as nz:
  assert nz.testzip() is None
  assert all(nz.read(inf.filename)==z.read(inf.filename) for inf in z.infolist() if inf.filename!='word/document.xml')
 # projection both signals
 b=dm.find(W+'body');sect=deepcopy(b.find(W+'sectPr'))
 for node in list(b):b.remove(node)
 for p in patches:
  f=E.fromstring(b'<w:body xmlns:w="'+N['w'].encode()+b'">'+base64.b64decode(p['fragment_b64'])+b'</w:body>')
  for n in list(f):b.append(n)
 b.append(sect)
 projection=D/'ADDITIONAL-V2-PROJECTION.docx'
 with ZipFile(projection,'w') as nz:
  for inf in z.infolist():nz.writestr(copy(inf),E.tostring(dm,encoding='UTF-8',xml_declaration=True,standalone=True) if inf.filename=='word/document.xml' else z.read(inf.filename))
 receipt=dict(status='new substantive proof-bearing signals; fresh critiques pending',base_sha256=H(SRC.read_bytes()),candidate_sha256=H(OUT.read_bytes()),original_anchor_count=len(M),candidate_anchor_count=len(nm),raw_exact_inverse=True,patches=patches,projection_sha256=H(projection.read_bytes()),lean_sha256=H((D/'SIGNALS.lean').read_bytes()))
 (D/'NATIVE-V2-RECEIPT.json').write_text(json.dumps(receipt,ensure_ascii=False,indent=2));(D/'models-input.json').write_text(json.dumps([{'anchor':r['anchor'],'version':'after','text':r['text']} for r in allrows],ensure_ascii=False,indent=2))
 print(receipt['candidate_sha256'],len(allrows),[p['fragment_sha256'] for p in patches])
