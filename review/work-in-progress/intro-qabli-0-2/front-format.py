from zipfile import ZipFile
from lxml import etree as E
from copy import copy,deepcopy
from pathlib import Path
import hashlib,json,sys
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
P='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
base,out,rep=map(Path,sys.argv[1:4])
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
with ZipFile(base) as z:
 root=E.fromstring(z.read('word/document.xml'));r=deepcopy(root);idx={p.get(P):p for p in r.iter(W+'p') if p.get(P)}
 changes=[]
 title=idx['700C6001'];t=''.join(x.text or '' for x in title.iter(W+'t'))
 assert 'المحتويات' in t or 'الفهرس' in t,t
 before=deepcopy(title)
 for run in title.iter(W+'r'):
  if not any(x.text for x in run.iter(W+'t')):continue
  pr=run.find(W+'rPr')
  if pr is None:pr=E.Element(W+'rPr');run.insert(0,pr)
  for key in ('b','bCs'):
   n=pr.find(W+key)
   if n is None:n=E.Element(W+key);pr.append(n)
   n.set(W+'val','1')
 changes.append((title,before,{'anchor':'700C6001','text':t,'bold':True}))
 for a in ('76ED1003','76ED1007','76ED1008'):
  p=idx[a];before=deepcopy(p);ts=list(p.iter(W+'t'));old=''.join(x.text or '' for x in ts)
  assert old.strip() in ['حسب الحاجة','بحسب الحاجة','مشترك'],(a,old)
  if old.strip()=='مشترك':continue
  assert len(ts)==1,(a,old)
  ts[0].text='مشترك'
  changes.append((p,before,{'anchor':a,'old':old,'new':'مشترك'}))
 modified=E.tostring(r,encoding='UTF-8',xml_declaration=True,standalone=True)
 for node,before,_ in changes:node.getparent().replace(node,before)
 assert E.tostring(r,method='c14n')==E.tostring(root,method='c14n')
 with ZipFile(out,'w') as o:
  for x in z.infolist():o.writestr(copy(x),modified if x.filename=='word/document.xml' else z.read(x.filename))
 with ZipFile(out) as o:assert all(z.read(k)==o.read(k) for k in z.namelist() if k!='word/document.xml')
 d={'base_sha256':sha(base),'candidate_sha256':sha(out),'changes':[x[2] for x in changes],'inverse_canonical_exact':True,'all_other_package_parts_exact':True}
 rep.write_text(json.dumps(d,ensure_ascii=False,indent=2));print(json.dumps(d,ensure_ascii=False))
