#!/usr/bin/env python3
"""Fit classic active running-header tables to actual section printable width; preserve PAGE/STYLEREF etc."""
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
from collections import defaultdict
import hashlib,copy,json,sys,posixpath
from transform_geometry import W,D,q,num,get,allocate,h
R='{http://schemas.openxmlformats.org/officeDocument/2006/relationships}'
s=Path(sys.argv[1]);o=Path(sys.argv[2]);assert s!=o and not o.exists()
def stable(root):
 for t in root.iter(q('tbl')):
  p=t.find(q('tblPr'))
  for tag in ['tblW','jc','tblInd']:
   c=p.find(q(tag))
   if c is not None:p.remove(c)
  g=t.find(q('tblGrid'));t.remove(g)
  for tc in t.findall(q('tr')+'/'+q('tc')):
   p=tc.find(q('tcPr'));e=p.find(q('tcW'))
   if e is not None:p.remove(e)
 return E.tostring(root,method='c14n',exclusive=True)
with ZipFile(s)as z:
 root=E.fromstring(z.read(D));rels=E.fromstring(z.read('word/_rels/document.xml.rels'))
 targets={e.get('Id'):posixpath.normpath(posixpath.join('word',e.get('Target')))for e in rels}
 used=defaultdict(set)
 for se in root.iter(q('sectPr')):
  sz=se.find(q('pgSz'));mg=se.find(q('pgMar')); width=num(sz,'w')-num(mg,'left')-num(mg,'right')-num(mg,'gutter')
  for rr in se:
   if rr.tag in [q('headerReference'),q('footerReference')]:used[targets[rr.get(R+'id')]].add(width)
 changes={};report=[]
 for part,widths in used.items():
  if not part.endswith(('headerClassicOdd.xml','headerClassicEven.xml')):continue
  assert len(widths)==1,(part,widths)
  target=next(iter(widths));before=z.read(part);rt=E.fromstring(before);oldstable=stable(E.fromstring(before))
  for t in rt.iter(q('tbl')):
   p=t.find(q('tblPr'));g=t.find(q('tblGrid'));old=tuple(num(x,'w')for x in g.findall(q('gridCol')));new=allocate(old,target)
   for col,k in zip(g.findall(q('gridCol')),new):col.set(q('w'),str(k))
   p.find(q('tblW')).set(q('w'),str(target))
   jc=p.find(q('jc'))
   if jc is None:
    jc=E.Element(q('jc'));p.insert(p.index(p.find(q('tblW')))+1,jc)
   jc.set(q('val'),'center')
   for tr in t.findall(q('tr')):
    pos=0
    for tc in tr.findall(q('tc')):
     p0=tc.find(q('tcPr'));span=num(p0.find(q('gridSpan')),'val',1);el=p0.find(q('tcW'))
     assert get(el,'type')=='dxa';el.set(q('w'),str(sum(new[pos:pos+span])));pos+=span
    assert pos==len(new)
   report.append({'part':part,'old_grid':old,'new_grid':new,'width':target,'fields':[x.text for x in rt.iter(q('instrText'))]})
  out=E.tostring(rt,encoding='UTF-8',xml_declaration=True,standalone=True)
  assert stable(E.fromstring(out))==oldstable;changes[part]=out
 with ZipFile(o,'w')as w:
  w.comment=z.comment
  for i in z.infolist():w.writestr(copy.copy(i),changes.get(i.filename,z.read(i.filename)))
 with ZipFile(o)as w:
  assert w.testzip()is None and all(w.read(k)==z.read(k)for k in z.namelist()if k not in changes)
out={'source_sha':h(s.read_bytes()),'candidate_sha':h(o.read_bytes()),'changed_parts':list(changes),'exact_outside':True,'exact_content_field_invariant':True,'report':report};o.with_suffix('.headers.json').write_text(json.dumps(out,indent=2));print(json.dumps(out))
