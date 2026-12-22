import json,sys,gc,ctypes
from zipfile import ZipFile
from hashlib import sha256
from pathlib import Path
from lxml import etree as E
import proof_explanation_appendix as a
from reviewed_qabli6_row12 import verify as verify_row12, restore_for_replay as restore_row12
W,A=a.W,a.A
C='{http://schemas.openxmlformats.org/drawingml/2006/chart}'
rows=json.load(open('review/q13-q15-round5-signals-review.json'))['changed']
def pack(path,new):
 with ZipFile(path) as z:
  assert z.testzip() is None
  x=E.fromstring(z.read(a.DOCUMENT),E.XMLParser(huge_tree=True))
  if new:verify_row12(x)
  assert restore_row12(x)==int(new)
  ps={p.get(A):p for p in x.iter(W+'p') if p.get(A)}
  texts={k:''.join(t.text or '' for t in p.iter(W+'t')) for k,p in ps.items()}
  for k,v in rows.items():assert texts[k]==v['new' if new else 'old'],k
  assert len(list(x.iter(W+'footnoteReference')))==71 and len(list(x.iter(C+'chart')))==2
  note=a.verify_local(x,strict=new);assert (note['notes'],note['paragraphs'],note['units'])==(169,768,39)
  for k in rows:
   for n in ps[k].iter(W+'t'):n.text=None
  for v in x.iter('{http://schemas.openxmlformats.org/drawingml/2006/wordprocessingDrawing}docPr'):
   if v.get('name','').startswith('رسم الجدول '):v.set('id','0')
  for v in x.iter(C+'chart'):v.set('{http://schemas.openxmlformats.org/officeDocument/2006/relationships}id','rId0')
  signature=sha256(a.c14n(x)).hexdigest()
  other={n:sha256(z.read(n)).hexdigest() for n in z.namelist() if n=='word/footnotes.xml' or n.startswith(('word/charts/qabli-zero-','word/embeddings/qabli-zero-','word/charts/_rels/qabli-zero-'))}
  return texts,signature,other,set(z.namelist())
old,so,go,no=pack(sys.argv[1],False);gc.collect()
try:ctypes.CDLL(None).malloc_trim(0)
except AttributeError:pass
new,sn,gn,nn=pack(sys.argv[2],True)
assert old.keys()==new.keys() and so==sn and go==gn and no==nn
assert {k for k in old if old[k]!=new[k]}==set(rows)
print('exact',len(rows),'text changes; exact row12 page-safe geometry, other proof geometry unchanged, 71 footnotes, native charts, 169/768/39',sha256(Path(sys.argv[2]).read_bytes()).hexdigest())
