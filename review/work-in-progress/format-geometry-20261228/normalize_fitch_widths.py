#!/usr/bin/env python3
"""Repair stale copied half-width row geometry in 36 audited top-level Fitch tables.
Every audited row has empty/number rail cells followed by the sole textual cell, no h/vMerge, no non-last spans.
Normalize only tcW and final gridSpan; preserve native rail borders/row/cell/text topology, exact outside canonical inverse."""
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
from collections import Counter
import argparse,hashlib,copy,json
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId';D='word/document.xml';q=lambda x:W+x
h=lambda b:hashlib.sha256(b).hexdigest();get=lambda e,k:e.get(q(k))if e is not None else None
n=lambda e,k,d=0:int(get(e,k))if get(e,k)else d
IDS=set("60D5AB29 62148741 44C881F4 65F7B9EF 7C7B8BC7 651B0FA0 36AD0E04 1A004627 34CDEDFD 33F7ECEB 4282264A 5CE7FE34 126CAF23 43455C27 0873AC08 7F220931 3553094E 6233D6EB 4FB67539 7CDEB0A8 4E09C80B 0E567FBD 2BFC6950 6050CB6C 0B91F75C 47693765 62962E0F 7810B735 1A3A254B 2BE0B421 1C79EFB4 5D9A4E9C 4012D8DA 708074EB 4710FC49 33088B79".split())
def first(t):return next((p.get(A)for p in t.iter(q('p'))if p.get(A)),None)
def stable(t):
 c=copy.deepcopy(t)
 for tr in c.findall(q('tr')):
  for tc in tr.findall(q('tc')):
   p=tc.find(q('tcPr'));cw=p.find(q('tcW'));cw.attrib.pop(q('w'),None);gs=p.find(q('gridSpan'))
   if gs is not None:p.remove(gs)
 return h(E.tostring(c,method='c14n',exclusive=True))
def main(a):
 with ZipFile(a.source)as z:
  raw=z.read(D);root=E.fromstring(raw);body=root.find(q('body'));before=h(E.tostring(root,method='c14n',exclusive=True));found=set();patches=[];reports=[]
  for t in body.findall(q('tbl')):
   id=first(t)
   if id not in IDS:continue
   assert id not in found;found.add(id)
   cap=get(t.find(q('tblPr')+'/'+q('tblCaption')),'val')or '';assert 'Fitch'in cap
   g=t.find(q('tblGrid'));grid=[n(e,'w')for e in g.findall(q('gridCol'))];N=len(grid);assert N>=2 and min(grid)>0
   old=copy.deepcopy(t);oldstable=stable(t);rows=0;cells_changed=0;span_changes=0;old_under=0
   for tr in t.findall(q('tr')):
    cells=tr.findall(q('tc'));assert 2<=len(cells)<=N
    rp=tr.find(q('trPr'));assert not n(rp.find(q('gridBefore'))if rp is not None else None,'val') and not n(rp.find(q('gridAfter'))if rp is not None else None,'val')
    prs=[tc.find(q('tcPr'))for tc in cells];assert all(p is not None and p.find(q('hMerge'))is None and p.find(q('vMerge'))is None for p in prs)
    assert all(n(p.find(q('gridSpan')),'val',1)==1 for p in prs[:-1])
    # Numeric step cell only, otherwise empty native rails. The last cell is the sole text-bearing proof cell.
    assert all((not s or s.isdigit())for s in [''.join(x.text or ''for x in tc.iter(q('t'))).strip()for tc in cells[:-1]])
    assert all(get(p.find(q('tcW')),'type')=='dxa'for p in prs)
    olds=[n(p.find(q('gridSpan')),'val',1)for p in prs];assert sum(olds)<=N
    if sum(olds)<N:old_under+=1
    remaining=N-len(cells)+1;expected=grid[:len(cells)-1]+[sum(grid[len(cells)-1:])]
    edited=False
    for p,v in zip(prs,expected):
     cw=p.find(q('tcW'))
     if n(cw,'w')!=v:cw.set(q('w'),str(v));cells_changed+=1;edited=True
    pp=prs[-1];gs=pp.find(q('gridSpan'))
    if n(gs,'val',1)!=remaining:
     if remaining==1:
      if gs is not None:pp.remove(gs)
     elif gs is None:
      gs=E.Element(q('gridSpan'));gs.set(q('val'),str(remaining));pp.insert(pp.index(pp.find(q('tcW')))+1,gs)
     else:gs.set(q('val'),str(remaining))
     span_changes+=1;edited=True
    if edited:rows+=1
    assert sum(n(p.find(q('gridSpan')),'val',1)for p in prs)==N
    assert sum(n(p.find(q('tcW')),'w')for p in prs)==sum(grid)
   assert stable(t)==oldstable
   patches.append((t,old));reports.append({'anchor':id,'caption':cap,'grid':grid,'changed_rows':rows,'actual_cell_widths_changed':cells_changed,'span_repairs':span_changes,'inherited_underfill_rows':old_under,'proof_content_border_topology_invariant':oldstable})
  assert found==IDS,(len(found),sorted(IDS-found))
  after=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
  for dst,old in patches:body.replace(dst,old)
  assert h(E.tostring(root,method='c14n',exclusive=True))==before
  with ZipFile(a.output,'w')as w:
   w.comment=z.comment
   for i in z.infolist():w.writestr(copy.copy(i),after if i.filename==D else z.read(i.filename))
  with ZipFile(a.output)as w:assert w.testzip()is None and all(w.read(k)==z.read(k)for k in z.namelist()if k!=D)
  report={'source_sha':h(a.source.read_bytes()),'candidate_sha':h(a.output.read_bytes()),'exact_canonical_inverse':before,'other_zip_parts_exact':True,'table_count':len(reports),'changed_rows':sum(x['changed_rows']for x in reports),'cell_widths_changed':sum(x['actual_cell_widths_changed']for x in reports),'span_repairs':sum(x['span_repairs']for x in reports),'records':reports};a.output.with_suffix('.fitch-normalize.json').write_text(json.dumps(report,indent=1));print(json.dumps({k:v for k,v in report.items()if k!='records'}))
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('output',type=Path);a=p.parse_args();assert a.source.resolve()!=a.output.resolve()and not a.output.exists();main(a)
