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
OUT=D/'Q32-DYNAMIC-NATIVE.docx'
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
 raw=z.read('word/document.xml');dom=E.fromstring(raw);ps=dom.xpath('//w:body//w:p',namespaces=N);M={q.get(A):q for q in ps if q.get(A)};idx={q.get(A):i for i,q in enumerate(ps) if q.get(A)};bd=bounds(raw)
 assert M['14312C8C'].getparent().tag==W+'body'
 assert idx['28563328']<idx['14312C8C']
 samples={'heading':'77E90520','body':'423D93DC','subheading':'105FEB66','premise':'74327540','step':'76D00A11','result':'1BF9E020','appendix':'239E606B','objection':'0DE5C184','rail':'3CB877EE'}
 template=M['3CB877EE'].getparent().getparent().getparent()
 def rail_table(rs):
  table=deepcopy(template);trows=table.findall(W+'tr')
  for tr in trows:table.remove(tr)
  for j,r in enumerate(rs):
   tr=deepcopy(trows[0 if j==0 else 1]);content=None
   for tc in tr.findall(W+'tc'):
    for q in tc.findall(W+'p'):
     if q.get(A):content=tc;tc.remove(q);break
   assert content is not None
   p=r['p'];content.append(p)
   for q in tr.xpath('.//w:p',namespaces=N):
    if q is not p:q.attrib.pop(A,None);q.attrib.pop(T,None)
   table.append(tr)
  return table
 rows=[];nodes=[];parts=[]
 for file,scope,discharge in [('ATTRIBUTION.txt',(6,8),9),('JOINT.txt',(5,7),8)]:
  lines=(D/file).read_text().splitlines();rs=[]
  for j,t in enumerate(lines):
   a=f'D2D32{len(rows)+1:03X}';assert a not in M
   match=re.match(r'^([٠-٩]+) ',t);step=int(match.group(1).translate(str.maketrans('٠١٢٣٤٥٦٧٨٩','0123456789'))) if match else None
   k='heading' if j==0 else 'subheading' if t in ('المقدمات المثبتة','البرهان') else 'premise' if re.match(r'^م[٠-٩] ',t) else 'rail' if step is not None and scope[0]<=step<=scope[1] else 'step' if step is not None else 'result' if t.startswith('النتيجة') else 'appendix' if t=='ملحق الاعتراضات' else 'objection' if t.startswith('اعتراض ') else 'body'
   p=deepcopy(M[samples[k]]);p.set(A,a);p.set(T,a)
   for child in list(p):
    if child.tag!=W+'pPr':p.remove(child)
   pp=p.find(W+'pPr')
   if k!='rail':
    for x in list(pp):
     if x.tag in (W+'pBdr',W+'numPr',W+'pageBreakBefore'):pp.remove(x)
   if k in ('heading','subheading','appendix'):
    if pp.find(W+'keepNext') is None:pp.append(E.Element(W+'keepNext'))
   r=E.SubElement(p,W+'r');pr=M[samples[k]].find(W+'r').find(W+'rPr')
   if pr is not None:r.append(deepcopy(pr))
   E.SubElement(r,W+'t').text=t
   assert text(p)==t
   row=dict(anchor=a,text=t,text_sha256=H(t),kind=k,step=step,p=p,signal=file)
   rs.append(row);rows.append(row)
  i=0;part_nodes=[]
  while i<len(rs):
   if rs[i]['step']==scope[0]:
    group=rs[i:i+scope[1]-scope[0]+1];assert [r['step'] for r in group]==list(range(scope[0],scope[1]+1))
    part_nodes.append(rail_table(group));i+=len(group);continue
   part_nodes.append(rs[i]['p']);i+=1
  nodes+=part_nodes;parts.append(dict(signal=file,anchors=[r['anchor'] for r in rs],fitch_scope=list(scope),discharge=discharge))
 frag=b''.join(E.tostring(q,encoding='UTF-8',with_tail=False) for q in nodes)
 pos=bd['14312C8C'][0];new=raw[:pos]+frag+raw[pos:]
 assert new.count(frag)==1 and new.replace(frag,b'',1)==raw
 dm=E.fromstring(new);nm={q.get(A):q for q in dm.xpath('//w:body//w:p',namespaces=N) if q.get(A)};nb=bounds(new)
 assert len(nm)==len(M)+47 and [a for a in nm if a in M]==list(M)
 assert all(raw[slice(*bd[a])]==new[slice(*nb[a])] for a in M)
 for r in rows:
  a=r['anchor'];assert text(nm[a])==r['text'];r.pop('p');r.update(raw_sha256=H(new[slice(*nb[a])]),c14n_sha256=H(c14(nm[a])))
 guards='4671B7A5 5714922E 5E69A443 545921D6 7A73FE62 4EF2E82B 57C1891E 134810ED 4EBE131D 458D95BA 3D00EF17 67E11B39 41DE39B1 055808EE 0FDA3F8E 56348084 2279F8F2 28563328 14312C8C 1BF10D4F 09985888 4015AE00 1EC63485 34D9977A 1A94EFE6 5990DD9B 2C6F47DF 3BAE6E32'.split()
 locks=[dict(anchor=a,position=idx[a],text=text(M[a]),text_sha256=H(text(M[a])),raw_sha256=H(raw[slice(*bd[a])]),c14n_sha256=H(c14(M[a]))) for a in guards]
 with ZipFile(OUT,'w') as nz:
  for inf in z.infolist():nz.writestr(copy(inf),new if inf.filename=='word/document.xml' else z.read(inf.filename))
 with ZipFile(OUT) as nz:
  assert nz.testzip() is None
  assert all(nz.read(inf.filename)==z.read(inf.filename) for inf in z.infolist() if inf.filename!='word/document.xml')
 # Exact projection only the appended signal scope, all original formatting parts retained.
 b=dm.find(W+'body');sect=deepcopy(b.find(W+'sectPr'))
 for q in list(b):b.remove(q)
 f=E.fromstring(b'<w:body xmlns:w="'+N['w'].encode()+b'">'+frag+b'</w:body>')
 for q in list(f):b.append(q)
 b.append(sect)
 projection=D/'Q32-DYNAMIC-PROJECTION.docx'
 with ZipFile(projection,'w') as nz:
  for inf in z.infolist():nz.writestr(copy(inf),E.tostring(dm,encoding='UTF-8',xml_declaration=True,standalone=True) if inf.filename=='word/document.xml' else z.read(inf.filename))
 rec=dict(status='two independent new philosophical proof signals; fresh blind criticism pending',base_sha256=H(SRC.read_bytes()),candidate_sha256=H(OUT.read_bytes()),original_anchor_count=len(M),candidate_anchor_count=len(nm),insertion_before='14312C8C',previous_text_anchor='28563328',fragment_sha256=H(frag),fragment_b64=B(frag),raw_exact_inverse=True,all_original_paragraph_raw_exact=True,original_ids_order_exact=True,parts=parts,new_rows=rows,source_locks=locks,projection_sha256=H(projection.read_bytes()),lean_sha256=H((D/'Agency.lean').read_bytes()),lean_log_sha256=H((D/'LEAN.log').read_bytes()))
 (D/'NATIVE-RECEIPT.json').write_text(json.dumps(rec,ensure_ascii=False,indent=2))
 # exact native text, not the draft.
 (D/'models-input.json').write_text(json.dumps([{'anchor':r['anchor'],'version':'after','text':text(nm[r['anchor']])} for r in rows],ensure_ascii=False,indent=2))
 print(rec['candidate_sha256'],len(rows),len(locks),rec['fragment_sha256'])
