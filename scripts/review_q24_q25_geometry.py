"""Exact Q24 page break and discharge carriers guarded for both publication stages."""
from copy import deepcopy
from pathlib import Path
from hashlib import sha256
from lxml import etree as E
import json,gzip,base64
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
M=json.loads((Path(__file__).resolve().parents[1]/"review/q24-discharge-geometry.json").read_text())
IDS=['38B402D4','6CDD4ED0','01256C90','13C2927A','2A7A14B6','2879468C','4F94426F','05C58F28','07119FD7','4A2DB852','57050AFD','778366A5']
BREAK={'canonical':('d289b0c6f7500ac9bf81753502b88fac6e0faf10a7f821ff88d5c4a811485fa7','82d1db52e63d6a066492ad560a5738a2fe145076cf5e1ac4d74f7d9ad979c102'),'pre_schema':('23123f6a8b60eb197f4f121cbae6874726f212f9a89870b7a6c0c6278a856b5f','1e485dfcb70c8e9dbd3926573832ddac494e0e373c8cb7e6e2c59dc9fbf92749')}
def raw(x):return E.tostring(x,method='c14n',exclusive=True)
def h(x):return sha256(raw(x)).hexdigest()
def pids(el):return [x.get(A) for x in el.iter(W+'p') if x.get(A)]
def para(root,pid):
 p=[x for x in root.iter(W+'p') if x.get(A)==pid];assert len(p)==1,(pid,len(p));return p[0]
def apply_page(root,pid,reverse=False):
 assert pid in ('09FB1899','234BB563');pp=para(root,pid).find(W+'pPr');actual=h(pp)
 for stage,(old,new) in BREAK.items():
  if actual in (old,new):break
 else:raise ValueError(('unknown exact Q24 page properties',actual))
 if actual==(old if reverse else new):return 0
 if reverse:
  x=pp.find(W+'pageBreakBefore');assert x is not None and x.get(W+'val')=='1';pp.remove(x)
 else:
  assert pp.find(W+'pageBreakBefore') is None;x=E.Element(W+'pageBreakBefore');x.set(W+'val','1');pp.insert(0,x)
 assert h(pp)==(old if reverse else new)
 return 1

def apply_discharge(root,reverse=False):
 b=root.find(W+'body');p=para(root,IDS[0]);t=next(x for x in p.iterancestors() if x.tag==W+'tbl');assert t.getparent() is b and t.find(W+'tblPr/'+W+'tblCaption').get(W+'val')=='MainFitchContinuous';idx=b.index(t)
 assert pids(b[idx-1])[0]=='4DA11BCA'
 matches=[]
 for stage in ('canonical','pre_schema'):
  m=M['manifest'][stage]
  if h(t)==m['old_hash']:matches.append((stage,m,False))
  elif [h(x) for x in list(b)[idx:idx+5]]==m['new_hashes']:matches.append((stage,m,True))
 assert len(matches)==1,('unknown Q24 carrier',h(t),pids(t));stage,m,already=matches[0]
 n=5 if already else 1
 assert pids(b[idx+n])[0]=='0705C6E0'
 before=list(b)[idx:idx+n];assert [pid for e in before for pid in pids(e)]==IDS
 assert [[n.text or '' for n in p.iter(W+'t')] for e in before for p in e.iter(W+'p') if p.get(A)]==m['slots']
 if already!=reverse:return 0
 if reverse:
  old=E.fromstring(gzip.decompress(base64.b64decode(M['oldTableSnapshotsGzipBase64'][stage])));assert h(old)==m['old_hash'];new=[old]
 else:
  rows=t.findall(W+'tr');assert len(rows)==12
  def table(rs):
   x=deepcopy(t)
   for z in x.findall(W+'tr'):x.remove(z)
   for row in rs:x.append(deepcopy(row))
   return x
  def p_root(row):return deepcopy(next(x for x in row.iter(W+'p') if x.get(A)))
  new=[table(rows[:3]),p_root(rows[3]),table(rows[4:8]),p_root(rows[8]),table(rows[9:12])]
  assert [h(x) for x in new]==m['new_hashes']
 assert [pid for e in new for pid in pids(e)]==IDS
 for e in before:b.remove(e)
 for i,e in enumerate(new):b.insert(idx+i,e)
 return 1

def apply_geometry(root,reverse=False):
 return apply_discharge(root,reverse=reverse)+apply_page(root,'09FB1899',reverse=reverse)+apply_page(root,'234BB563',reverse=reverse)
