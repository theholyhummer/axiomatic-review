from zipfile import ZipFile
from lxml import etree as E
from pathlib import Path
import json,hashlib
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId';D=Path(__file__).parent
starts=['34286FA6','1AA74573','69119889','0B5FC78E','047A50F7']
for v,f in [('reviewed','restored-root/edits/r2-reviewed.docx'),('broad','restored-root/broad-7a283dd2.docx')]:
 with ZipFile(f)as z:
  root=E.fromstring(z.read('word/document.xml'));ps=[(p.get(A),''.join(t.text or '' for t in p.iter(W+'t')))for p in root.iter(W+'p')];pos=[next(i for i,(a,t)in enumerate(ps)if a==s)for s in starts]
  for n,(lo,hi)in enumerate(zip(pos,pos[1:]),46):
   x={a:t for a,t in ps[lo:hi]if a and t.strip()};json.dump(x,open(D/f'w{n}-{v}.json','w'),ensure_ascii=False,indent=1);print(n,v,len(x))
