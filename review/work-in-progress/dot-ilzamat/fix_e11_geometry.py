from pathlib import Path
from lxml import etree as E
import zipfile,copy,sys,re,hashlib
host,out=map(Path,sys.argv[1:])
with zipfile.ZipFile(host)as z:d=z.read('word/document.xml')
k=b'231FA085';p=d.index(b'w14:paraId="'+k+b'"')
# XML token stack nearest open row with nested content, skip innermost single-line row.
stack=[]
for m in re.finditer(rb'<(/?)(w:(?:tr|tbl|tc|p))(?=\s|>)[^>]*>',d[:p],re.S):
 tag=m.group(2)
 if m.group(1):
  assert stack[-1][0]==tag,(tag,stack[-1]);stack.pop()
 elif not m.group().endswith(b'/>'):stack.append((tag,m.start()))
rows=[i for t,i in stack if t==b'w:tr'];print('ancestor rows',rows)
assert len(rows)>=2
q=d[rows[0]:rows[0]+300]
assert re.search(rb'<w:trPr><w:cantSplit/></w:trPr>',q),q
s=rows[0]+q.index(b'<w:cantSplit/>');x=d[:s]+d[s+len(b'<w:cantSplit/>'):]
assert x[:s]+b'<w:cantSplit/>'+x[s:]==d
with zipfile.ZipFile(host)as z,zipfile.ZipFile(out,'w')as o:
 for i in z.infolist():o.writestr(copy.copy(i),x if i.filename=='word/document.xml'else z.read(i.filename))
print('geometry',hashlib.sha256(out.read_bytes()).hexdigest())
