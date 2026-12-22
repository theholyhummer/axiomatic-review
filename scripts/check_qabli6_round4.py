"""Verify ten exact text changes plus the single reversible Qabli VI page carrier."""
import json,sys,gc,ctypes
from zipfile import ZipFile
from hashlib import sha256
from pathlib import Path
from lxml import etree as E
import proof_explanation_appendix as a
from reviewed_qabli6_page_rows import verify,restore_for_replay,counts
W,A=a.W,a.A
C='{http://schemas.openxmlformats.org/drawingml/2006/chart}'
rows=json.load(open('review/qabli6-round4-review.json'))['changed']
assert len(rows)==10

def pack(path,new):
 with ZipFile(path) as z:
  assert z.testzip() is None
  x=E.fromstring(z.read(a.DOCUMENT),E.XMLParser(huge_tree=True))
  counts_before=counts(x)
  if new:
   verify(x)
   assert restore_for_replay(x)==1
  else:
   assert restore_for_replay(x)==0
  assert counts(x)['QabliFitch']==138 and counts(x)['QabliExhaustiveDivision']==56
  assert counts(x)['QabliDivisionConnector']==112 and counts(x)['QabliDivisionBranchProof']==112
  ps={p.get(A):p for p in x.iter(W+'p') if p.get(A)}
  texts={k:''.join(t.text or '' for t in p.iter(W+'t')) for k,p in ps.items()}
  for k,v in rows.items():assert texts[k]==v['new' if new else 'old'],k
  assert len(list(x.iter(W+'footnoteReference')))==71 and len(list(x.iter(C+'chart')))==2
  note=a.verify_local(x,strict=True);assert (note['notes'],note['paragraphs'],note['units'])==(169,768,39)
  for k in rows:
   for n in ps[k].iter(W+'t'):n.text=None
  for v in x.iter('{http://schemas.openxmlformats.org/drawingml/2006/wordprocessingDrawing}docPr'):
   if v.get('name','').startswith('رسم الجدول '):v.set('id','0')
  for v in x.iter(C+'chart'):v.set('{http://schemas.openxmlformats.org/officeDocument/2006/relationships}id','rId0')
  signature=sha256(a.c14n(x)).hexdigest()
  other={n:sha256(z.read(n)).hexdigest() for n in z.namelist() if n=='word/footnotes.xml' or n.startswith(('word/charts/qabli-zero-','word/embeddings/qabli-zero-','word/charts/_rels/qabli-zero-'))}
  return texts,signature,other,set(z.namelist()),counts_before
old,so,go,no,co=pack(sys.argv[1],False);gc.collect()
try:ctypes.CDLL(None).malloc_trim(0)
except AttributeError:pass
new,sn,gn,nn,cn=pack(sys.argv[2],True)
assert old.keys()==new.keys() and so==sn and go==gn and no==nn
assert {k for k in old if old[k]!=new[k]}==set(rows)
assert cn-co=={'QabliDivisionContinuationPair':5,'QabliDivisionContinuationProof':5} and not (co-cn)
print('exact ten text changes plus six page-safe rows of the single division; all other proof geometry, 71 footnotes, native charts, 169/768/39',sha256(Path(sys.argv[2]).read_bytes()).hexdigest())
