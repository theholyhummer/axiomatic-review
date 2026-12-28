"""Reference default inheritance materialized in front matter only.
Transforms a formatted copy; all actual content, fields, note anchors and body outside front are preserved.
"""
import sys,copy,json,hashlib
from zipfile import ZipFile
from lxml import etree as E
from pathlib import Path
from apply_style import q,child,put,attr,styleid,txt,ppr,sem,arrange,P_ORDER
base,ref,out=map(Path,sys.argv[1:4])
H=lambda x:hashlib.sha256(x).hexdigest()
with ZipFile(base) as z,ZipFile(ref) as rz:
 d=E.fromstring(z.read('word/document.xml')); r=E.fromstring(rz.read('word/document.xml'))
 b=d.find(q('body'));rb=r.find(q('body'));assert txt(b[3])=='الوصل والفصل' and len(rb)>12
 before=sem(d)
 refs={}
 for p0 in rb[:12]:
  for p in p0.iter(q('p')):
   if txt(p).strip():refs[txt(p).strip()]=p
 count=0
 for p0 in b[1:12]:
  for p in p0.iter(q('p')):
   pid=p.get('{http://schemas.microsoft.com/office/word/2010/wordml}paraId')
   match=refs.get(txt(p).strip())
   if pid=='700B5012':match=list(rb[8].iter(q('p')))[1]
   if pid=='7EDC2910':
    pp=ppr(p);put(pp,'jc',{'val':'center'});put(pp,'ind',{'left':'0','right':'0','firstLine':'0'});arrange(pp,P_ORDER);count+=1;continue
   if match is None:continue
   rp=child(match,'pPr')
   if styleid(match)!='Normal':continue
   pp=ppr(p)
   if child(rp,'ind') is None:put(pp,'ind',{'left':'0','right':'0','firstLine':'0'})
   if child(rp,'jc') is None:put(pp,'jc',{'val':'center'})
   sp=child(pp,'spacing')
   if sp is None:sp=put(pp,'spacing',{'line':'280','lineRule':'auto','after':'55'})
   else:
    if attr(sp,'after') is None:sp.set(q('after'),'55')
    if attr(sp,'line') is None:sp.set(q('line'),'280');sp.set(q('lineRule'),'auto')
   arrange(pp,P_ORDER);count+=1
 assert sem(d)==before
 with ZipFile(out,'w') as w:
  for i in z.infolist():w.writestr(copy.copy(i),E.tostring(d,encoding='UTF-8',xml_declaration=True,standalone=True) if i.filename=='word/document.xml' else z.read(i))
 with ZipFile(out) as w:assert all(w.read(n)==z.read(n) for n in z.namelist() if n!='word/document.xml')
 print(json.dumps({'source_sha':H(base.read_bytes()),'target_sha':H(out.read_bytes()),'front_paragraphs_effective_defaults':count,'semantic_invariant':before,'other_parts_exact':True}))
