"""Guarded Q28 geometry repair. Exact profiles are recorded separately."""
from copy import deepcopy
from pathlib import Path
from hashlib import sha256
from lxml import etree as E
import json,gzip,base64
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
M=json.loads((Path(__file__).with_name('q28-geometry.json')).read_text())
def raw(x):return E.tostring(x,method='c14n',exclusive=True)
def h(x):return sha256(raw(x)).hexdigest()
def pids(x):return [p.get(A) for p in x.iter(W+'p') if p.get(A)]
def slots(x):return [[t.text or '' for t in p.iter(W+'t')] for e in x for p in e.iter(W+'p') if p.get(A)]
def para(root,pid):
 ps=[p for p in root.iter(W+'p') if p.get(A)==pid];assert len(ps)==1;return ps[0]
def table(root,pid):
 p=para(root,pid);t=next(x for x in p.iterancestors() if x.tag==W+'tbl')
 assert t.getparent() is root.find(W+'body') and t.find(W+'tblPr/'+W+'tblCaption').get(W+'val')=='MainFitchContinuous';return t
def payload(row):
 q=[x for x in row.iter(W+'p') if x.get(A)];assert len(q)==1;return q[0]
def build(root,t,config):
 rs=t.findall(W+'tr');donor=table(root,'7E023FE6')
 assert h(t.find(W+'tblPr'))==h(donor.find(W+'tblPr'))
 assert [h(r.find(W+'trPr')) for r in rs]==[h(donor.find(W+'tr/'+W+'trPr'))]*len(rs)
 grid=donor.find(W+'tblGrid');assert [x.get(W+'w') for x in grid.findall(W+'gridCol')]==['240','10226']
 def table_rows(indices):
  out=deepcopy(t)
  for rr in out.findall(W+'tr'):out.remove(rr)
  oldgrid=out.find(W+'tblGrid');out.replace(oldgrid,deepcopy(grid))
  for i in indices:
   row=deepcopy(rs[i]);cells=row.findall(W+'tc')
   # All old rows have first rail, final body. Keep that rail and the exact body paragraph.
   for c in cells[1:-1]:row.remove(c)
   cp=cells[-1].find(W+'tcPr');cp.find(W+'tcW').set(W+'w','10226')
   gs=cp.find(W+'gridSpan')
   if gs is not None:cp.remove(gs)
   out.append(row)
  return out
 new=[]
 for kind,idx in config['sequence']:
  if kind=='table':new.append(table_rows(idx))
  else:
   p=deepcopy(payload(rs[idx]));pr=p.find(W+'pPr')
   assert pr.find(W+'pBdr') is None and pr.find(W+'jc').get(W+'val')=='center' and pr.find(W+'ind').get(W+'right')=='0'
   new.append(p)
 return new
def apply_group(root,group,reverse=False):
 b=root.find(W+'body');t=table(root,group['ids'][0]);i=b.index(t);matches=[]
 for stage,m in group['profiles'].items():
  if h(t)==m['old_hash']:matches.append((stage,m,False))
  elif [h(x) for x in list(b)[i:i+len(m['new_hashes'])]]==m['new_hashes']:matches.append((stage,m,True))
 assert len(matches)==1,('unknown Q28 table exact state',group['ids'][0],h(t))
 stage,m,already=matches[0]
 n=len(m['new_hashes']) if already else 1
 old=list(b)[i:i+n]
 assert pids(b[i-1])==[group['before']] and pids(b[i+n])==[group['after']]
 assert [k for x in old for k in pids(x)]==group['ids'] and slots(old)==m['slots']
 if already!=reverse:return 0
 if reverse:
  restored=E.fromstring(gzip.decompress(base64.b64decode(m['snapshot'])))
  assert h(restored)==m['old_hash'];new=[restored]
 else:
  assert h(table(root,'7E023FE6'))==m['donor_hash']
  new=build(root,t,group);assert [h(x) for x in new]==m['new_hashes']
 assert [k for x in new for k in pids(x)]==group['ids'] and slots(new)==m['slots']
 for x in old:b.remove(x)
 for j,x in enumerate(new):b.insert(i+j,x)
 return 1
def apply_page(root,reverse=False):
 p=para(root,M['break']['anchor']);pp=p.find(W+'pPr')
 assert slots([p])==M['break']['slots']
 matches=[(stage,x) for stage,x in M['break']['profiles'].items() if h(pp) in (x['old'],x['new'])]
 assert len(matches)==1,('unknown Q28 page exact state',h(pp))
 stage,x=matches[0];old,new=x['old'],x['new']
 if h(pp)==(old if reverse else new):return 0
 if reverse:
  e=pp.find(W+'pageBreakBefore');assert e is not None and e.get(W+'val')=='1';pp.remove(e)
 else:
  assert pp.find(W+'pageBreakBefore') is None;e=E.Element(W+'pageBreakBefore',{W+'val':'1'});pp.insert(0,e)
 assert h(pp)==(old if reverse else new)
 return 1
def apply_geometry(root,reverse=False):
 # Profiles only cover exact stages actually captured. Pre-schema entries captured by full publisher replay and verified against canonical normalized geometry.
 return sum(apply_group(root,g,reverse=reverse) for g in M['groups'])+apply_page(root,reverse=reverse)
