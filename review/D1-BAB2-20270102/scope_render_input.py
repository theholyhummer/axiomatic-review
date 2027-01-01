"""Build render-only scoped extract. Never use as a working manuscript."""
from lxml import etree as E
from pathlib import Path
import copy,zipfile,sys,json,hashlib
W='http://schemas.openxmlformats.org/wordprocessingml/2006/main';I='http://schemas.microsoft.com/office/word/2010/wordml';ns={'w':W,'w14':I};q=lambda n:'{'+W+'}'+n
P=Path(sys.argv[1]); out=Path(sys.argv[2]); a,b=sys.argv[3:]
with zipfile.ZipFile(P) as z:
 r=E.fromstring(z.read('word/document.xml'));body=r.find(q('body'));kids=list(body)
 def top(anchor):
  p=r.xpath('//w:p[@w14:paraId=$a]',namespaces=ns,a=anchor);assert len(p)==1
  x=p[0]
  while x.getparent()!=body:x=x.getparent()
  assert x.tag==q('p'), 'boundary inside table'
  return kids.index(x)
 lo,hi=top(a),top(b)
 # Use the actual section settings active for the scoped range.
 sect=None
 for x in kids[hi:]:
  if x.tag==q('sectPr'):sect=x; break
  v=x.find('w:pPr/w:sectPr',ns) if x.tag==q('p') else None
  if v is not None:sect=v;break
 assert sect is not None
 if out.exists():raise FileExistsError(out)
 for x in kids[:lo]+kids[hi:]:body.remove(x)
 body.append(copy.deepcopy(sect))
 xml=E.tostring(r,encoding='UTF-8',xml_declaration=True,standalone=True)
 with zipfile.ZipFile(out,'w') as n:
  for m in z.infolist():n.writestr(m,xml if m.filename=='word/document.xml' else z.read(m.filename))
 print(json.dumps({'source':hashlib.sha256(P.read_bytes()).hexdigest(),'render_only_source':hashlib.sha256(out.read_bytes()).hexdigest(),'start_anchor':a,'end_anchor_exclusive':b,'top_level_count':hi-lo,'render_only':True}))
