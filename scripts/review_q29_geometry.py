"""Exact native Q29 geometry overlay. Canonical and observed pre-schema profiles."""
from copy import deepcopy
from pathlib import Path
from lxml import etree as E
from review_q28_geometry import W,A,raw,h,pids,slots,para,table
import json,gzip,base64
M=json.loads(Path(__file__).with_name('q29-main-geometry.json').read_text())
def build(root,t,m):
 donor=table(root,'284EAC00')
 assert h(donor)==m['donor_hash']
 assert h(t.find(W+'tblPr'))==h(donor.find(W+'tblPr'))
 assert [x.get(W+'w') for x in donor.findall(W+'tblGrid/'+W+'gridCol')]==['240','240','9986']
 dr=donor.findall(W+'tr')
 new=deepcopy(t)
 for row in new.findall(W+'tr'):new.remove(row)
 new.replace(new.find(W+'tblGrid'),deepcopy(donor.find(W+'tblGrid')))
 for j,k in enumerate(m['ids']):
  p=deepcopy(para(root,k))
  if j>=7:
   pr=p.find(W+'pPr');border=pr.find(W+'pBdr')
   assert border is not None and [E.QName(e).localname for e in border]==['right'];pr.remove(border)
  else:assert p.find(W+'pPr/'+W+'pBdr') is None
  row=deepcopy(dr[0 if j==0 else 5 if j==3 else 6 if 4<=j<=6 else 1])
  last=row.findall(W+'tc')[-1];ps=last.findall(W+'p');assert len(ps)==1;last.replace(ps[0],p);new.append(row)
 return new
def apply_geometry(root,reverse=False):
 b=root.find(W+'body');t=table(root,M['ids'][0]);i=b.index(t)
 profiles=[M]+([M['preschema']] if M.get('preschema') else [])
 matches=[]
 for m in profiles:
  if h(t)==m['new_hash']:matches.append((m,True))
  elif [h(x) for x in list(b)[i:i+3]]==m['old_hashes']:matches.append((m,False))
 assert len(matches)==1,('unknown exact Q29 geometry',h(t))
 m,already=matches[0];n=1 if already else 3
 before=list(b)[i:i+n]
 assert pids(b[i-1])==[m['before']] and pids(b[i+n])==[m['after']]
 assert [k for x in before for k in pids(x)]==m['ids'] and slots(before)==m['slots']
 if already!=reverse:return 0
 if reverse:
  new=[E.fromstring(gzip.decompress(base64.b64decode(x))) for x in m['snapshots']]
  assert [h(x) for x in new]==m['old_hashes']
 else:
  new=[build(root,t,m)];assert h(new[0])==m['new_hash']
 assert slots(new)==m['slots'] and [k for x in new for k in pids(x)]==m['ids']
 for x in before:b.remove(x)
 for j,x in enumerate(new):b.insert(i+j,x)
 return 1
