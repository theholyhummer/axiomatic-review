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
OUT=D/'Q31-REAUTHORED-NATIVE-PREVIEW.docx'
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
first=json.loads((R/'checkpoint-0959/work/bab1-signal-q31-provenance-first/FIRST-MANIFEST.json').read_text())
assert first['base_sha']==H(SRC.read_bytes())
lines=(D/'DRAFT-Q31.txt').read_text().splitlines();assert len(lines)==55
with ZipFile(SRC) as z:
 raw=z.read('word/document.xml');dom=E.fromstring(raw);ps=dom.xpath('//w:body//w:p',namespaces=N);M={x.get(A):x for x in ps if x.get(A)};assert len(M)==sum(x.get(A) is not None for x in ps)
 idx={x.get(A):i for i,x in enumerate(ps) if x.get(A)};bd=bounds(raw)
 assert idx['082B0AF5']+2==idx['03CF6566'];assert idx['082B0AF5']+1==idx['3C6F053D']
 # Use a direct, native paragraph template in each genre. All actual new
 # text lives in new paragraphs only; original package bytes are untouched.
 samples={'heading':'77E90520','body':'74327540','subheading':'105FEB66','premise':'74327540','definition':'0DD4FE03','step':'76D00A11','result':'1BF9E020','appendix':'239E606B','classification':'D2C31001','objection':'0DE5C184','reply':'423D93DC','rail':'3CB877EE'}
 def clone(kind,a,t):
  p=deepcopy(M[samples[kind]])
  p.set(A,a);p.set(T,a)
  for child in list(p):
   if child.tag!=W+'pPr':p.remove(child)
  rp=M[samples[kind]].find(W+'r'); assert rp is not None
  run=E.SubElement(p,W+'r')
  rpr=rp.find(W+'rPr')
  if rpr is not None:run.append(deepcopy(rpr))
  tt=E.SubElement(run,W+'t');tt.text=t
  # Root steps must not have inherited proof bars; actual local scopes
  # are native two-cell tables only.
  pp=p.find(W+'pPr')
  if kind in ('step','result','reply','objection'):
   for x in list(pp):
    if x.tag in (W+'pBdr',W+'pageBreakBefore',W+'numPr'):pp.remove(x)
  if kind in ('heading','subheading','appendix','classification'):
   if pp.find(W+'keepNext') is None: pp.append(E.Element(W+'keepNext'))
  # Explicit RTL is inherited, but preserve native font and dimensions.
  return p
 rows=[]
 for i,t in enumerate(lines,1):
  a=f'D2B31{i:03X}'
  assert a not in M and a not in [x['anchor'] for x in rows]
  m=re.match(r'^([٠-٩]+) ',t)
  step=int(m.group(1).translate(str.maketrans('٠١٢٣٤٥٦٧٨٩','0123456789'))) if m else None
  if i==1:k='heading'
  elif t.startswith('المطلوب:'):k='body'
  elif t in ('المقدمات المثبتة:','التعريفات:') or t.startswith('البرهان '):k='subheading'
  elif t.startswith('م') and re.match(r'^م[٠-٩] ',t):k='premise'
  elif re.match(r'^ت[٠-٩] ',t):k='definition'
  elif step is not None:k='rail' if 12<=step<=17 or 21<=step<=22 else 'step'
  elif t.startswith('النتيجة:'):k='result'
  elif t.startswith('ملحق الاعتراضات'):k='appendix'
  elif t.startswith('اعتراضات '):k='classification'
  elif t.startswith('اعتراض '):k='objection'
  elif t.startswith('الجواب:'):k='reply'
  else:raise ValueError(t)
  p=clone(k,a,t)
  rows.append(dict(anchor=a,text=t,text_sha256=H(t),kind=k,step=step))
  assert text(p)==t
  rows[-1]['p']=p
 template=M['3CB877EE'].getparent().getparent().getparent()
 assert template.tag==W+'tbl'
 def rail_table(rs):
  table=deepcopy(template)
  trows=table.findall(W+'tr')
  for x in trows:table.remove(x)
  for k,row in enumerate(rs):
   tr=deepcopy(trows[0 if k==0 else 1])
   assert len(tr.findall(W+'tc'))==2
   # Find original content cell by anchored p; leave rail cell unanchored.
   cells=tr.findall(W+'tc')
   content=None
   for tc in cells:
    for p in tc.findall(W+'p'):
     if p.get(A):
      content=tc;tc.remove(p);break
   assert content is not None
   content.append(row['p'])
   for p in tr.xpath('.//w:p',namespaces=N):
    if p is not row['p']:
     p.attrib.pop(A,None);p.attrib.pop(T,None)
   table.append(tr)
  return table
 body_nodes=[];i=0
 while i<len(rows):
  row=rows[i]
  if row['step'] in (12,21):
   last=17 if row['step']==12 else 22
   count=last-row['step']+1
   group=rows[i:i+count];assert [x['step'] for x in group]==list(range(row['step'],last+1))
   body_nodes.append(rail_table(group));i+=count;continue
  body_nodes.append(row['p']);i+=1
 fragment=b''.join(E.tostring(x,encoding='UTF-8',with_tail=False) for x in body_nodes)
 ins=bd['082B0AF5'][1];assert raw[ins:bd['3C6F053D'][0]].strip()==b''
 altered=raw[:ins]+fragment+raw[ins:]
 assert altered.replace(fragment,b'',1)==raw and altered.count(fragment)==1
 d2=E.fromstring(altered);ps2=d2.xpath('//w:body//w:p',namespaces=N);M2={x.get(A):x for x in ps2 if x.get(A)};bd2=bounds(altered)
 assert len(M2)==len(M)+55
 assert [p.get(A) for p in ps2 if p.get(A) in M]==[p.get(A) for p in ps if p.get(A)]
 assert all(raw[slice(*bd[a])]==altered[slice(*bd2[a])] for a in M)
 for row in rows:
  a=row['anchor'];assert text(M2[a])==row['text'];row.pop('p');row['raw_sha256']=H(altered[slice(*bd2[a])]);row['c14n_sha256']=H(c14(M2[a]))
 guard_ids=[x['anchor'] for x in first['source_locks']]
 for a in ['76D00A10','76D00A11','76D00A12','76D00A13','76D00A14','76E30048','76E30049','76E3004A','76E3004B','6FFE0001','6FFE0012','6FFE0014','02936E3A','6CF865A2','4EC916F4','77E90523','3C6F053D']:
  if a not in guard_ids:guard_ids.append(a)
 locks=[]
 for a in guard_ids:
  p=M[a];actual_text=text(p);orig=next((x for x in first['source_locks'] if x['anchor']==a),None)
  if orig:assert actual_text==orig['text'] and H(actual_text)==orig['text_sha']
  locks.append(dict(anchor=a,position=idx[a],text=actual_text,text_sha256=H(actual_text),raw_sha256=H(raw[slice(*bd[a])]),c14n_sha256=H(c14(p)),role='boundary' if a in ['082B0AF5','03CF6566','3C6F053D'] else 'operative/verified contextual'))
 with ZipFile(OUT,'w') as nz:
  for inf in z.infolist():
   nz.writestr(copy(inf),altered if inf.filename=='word/document.xml' else z.read(inf.filename))
 with ZipFile(OUT) as nz:
  assert nz.testzip() is None
  assert all(nz.read(inf.filename)==z.read(inf.filename) for inf in z.infolist() if inf.filename!='word/document.xml')
 # A projection containing only the new scope, rendered for visual checking.
 b=d2.find(W+'body');sect=deepcopy(b.find(W+'sectPr'))
 for node in list(b):b.remove(node)
 frag=E.fromstring(b'<w:body xmlns:w="'+N['w'].encode()+b'">'+fragment+b'</w:body>')
 for x in list(frag):b.append(x)
 if sect is not None:b.append(sect)
 projection=D/'Q31-PROJECTION.docx'
 with ZipFile(projection,'w') as nz:
  for inf in z.infolist():nz.writestr(copy(inf),E.tostring(d2,encoding='UTF-8',xml_declaration=True,standalone=True) if inf.filename=='word/document.xml' else z.read(inf.filename))
 receipt={'status':'REAUTHORED SIGNAL using exact first checkpoint, not byte-identical V9/V10; independent proof and style review pending','base_sha256':H(SRC.read_bytes()),'candidate_sha256':H(OUT.read_bytes()),'insertion_after':'082B0AF5','following_blank':'3C6F053D','before_boundary':'03CF6566','fragment_sha256':H(fragment),'fragment_b64':B(fragment),'raw_exact_inverse':True,'all_original_paragraph_raw_exact':True,'original_ids_order_exact':True,'other_zip_parts_exact':len(z.infolist())-1,'original_anchor_count':len(M),'candidate_anchor_count':len(M2),'new_rows':rows,'source_locks':locks,'fitch':[{'scope':[12,17],'discharge':18},{'scope':[21,22],'discharge':23}],'projection_sha256':H(projection.read_bytes()),'lean_sha256':H((D/'SignalRecovered.lean').read_bytes()),'lean_log_sha256':H((D/'LEAN.log').read_bytes())}
 (D/'NATIVE-RECEIPT.json').write_text(json.dumps(receipt,ensure_ascii=False,indent=2))
 (D/'models-input.json').write_text(json.dumps([{'anchor':r['anchor'],'version':'after','text':r['text']} for r in rows],ensure_ascii=False,indent=2))
 print(receipt['candidate_sha256'],len(rows),len(locks),len(M),len(M2),H(fragment),receipt['projection_sha256'])
