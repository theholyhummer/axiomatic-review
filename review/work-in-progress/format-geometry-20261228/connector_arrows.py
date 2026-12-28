#!/usr/bin/env python3
"""Native DrawingML diagonal branches for verified 2x4 blank DivisionConnector tables.
Does not touch adjacent proof tables, content paragraphs, refs or rail topology. Optional --limit for pilot."""
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import copy,hashlib,json,argparse
from collections import Counter
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';A14='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
WP='{http://schemas.openxmlformats.org/drawingml/2006/wordprocessingDrawing}';A='{http://schemas.openxmlformats.org/drawingml/2006/main}';S='{http://schemas.microsoft.com/office/word/2010/wordprocessingShape}'
q=lambda n:W+n
h=lambda b:hashlib.sha256(b).hexdigest()
SPLIT=(((),('right',),(),()),(('right',),('top',),('top','right'),()))
RETURN=((('right',),('bottom',),('bottom','right'),()),((),('right',),(),()))
def make_arrow(px,py,flip,idn):
 # Inline native editable line. Arrow points from upper root/branch toward lower branch/root.
 r=E.Element(q('r'));dr=E.SubElement(r,q('drawing'));i=E.SubElement(dr,WP+'inline',nsmap={'wp':WP[1:-1],'a':A[1:-1],'wps':S[1:-1]})
 for k in ('distT','distB','distL','distR'):i.set(k,'0')
 E.SubElement(i,WP+'extent',cx=str(px),cy=str(py));E.SubElement(i,WP+'effectExtent',l='0',t='0',r='0',b='0')
 E.SubElement(i,WP+'docPr',id=str(idn),name='Exhaustive division arrow '+str(idn));E.SubElement(i,WP+'cNvGraphicFramePr')
 g=E.SubElement(i,A+'graphic');gd=E.SubElement(g,A+'graphicData',uri=S[1:-1]);wsp=E.SubElement(gd,S+'wsp');E.SubElement(wsp,S+'cNvSpPr')
 pr=E.SubElement(wsp,S+'spPr');xf=E.SubElement(pr,A+'xfrm')
 if flip:xf.set('flipH','1')
 E.SubElement(xf,A+'off',x='0',y='0');E.SubElement(xf,A+'ext',cx=str(px),cy=str(py));geom=E.SubElement(pr,A+'prstGeom',prst='line');E.SubElement(geom,A+'avLst')
 ln=E.SubElement(pr,A+'ln',w='8500',cap='flat');sf=E.SubElement(ln,A+'solidFill');E.SubElement(sf,A+'srgbClr',val='000000')
 E.SubElement(ln,A+'headEnd',type='none',w='sm',len='sm');E.SubElement(ln,A+'tailEnd',type='triangle',w='sm',len='sm')
 E.SubElement(wsp,S+'bodyPr')
 return r
def sig(t):
 return tuple(tuple(tuple(E.QName(x).localname for x in tc.find(q('tcPr')+'/'+q('tcBorders')) if x.get(q('val'))not in ['nil','none']) if tc.find(q('tcPr')+'/'+q('tcBorders'))is not None else () for tc in tr.findall(q('tc')))for tr in t.findall(q('tr')))
def content(t):
 # Full native proof content invariant incl IDs, text, math, fields, relationships. New arrow shapes intentionally ignored.
 return [(p.get(A14),tuple((x.tag,x.text,tuple(sorted(x.attrib.items())))for x in p.iter() if x.tag in [q('t'),q('instrText'),q('footnoteReference')]))for p in t.iter(q('p'))]
def invariant(root,selected):
 # All native content, XML structure, rails and drawing/media references outside the exact blank connector tables.
 hh=hashlib.sha256();ti=-1;walker=E.iterwalk(root,events=('start','end'))
 for event,e in walker:
  if not isinstance(e.tag,str):continue
  if event=='start' and e.tag==q('tbl'):
   ti+=1
   if ti in selected:
    hh.update(('SKIP_VERIFIED_BLANK_CONNECTOR:'+str(ti)).encode());walker.skip_subtree();continue
  if event=='start':hh.update(repr((e.tag,sorted(e.attrib.items()),e.text,e.tail,len(e))).encode())
  else:hh.update(e.tag.encode())
 return hh.hexdigest()
def main(a):
 with ZipFile(a.source)as z:
  raw=z.read('word/document.xml');root=E.fromstring(raw);before=content(root);ids=[int(e.get('id'))for e in root.iter(WP+'docPr') if (e.get('id')or '').isdigit()];nextid=max(ids+[0])+1
  n=0;records=[];skipped=[];selected=set()
  # Identify exact target table indexes before editing, with no content/anchored paragraphs/drawings/nested tables.
  for ti,t in enumerate(root.iter(q('tbl'))):
   ce=t.find(q('tblPr')+'/'+q('tblCaption'));nm=ce.get(q('val'))if ce is not None else ''
   if 'DivisionConnector' not in nm or sig(t)not in [SPLIT,RETURN]:continue
   if any((x.text or '').strip()for x in t.iter(q('t')))or any(True for _ in t.iter(q('drawing')))or any(x.get(A14)for x in t.iter(q('p')))or sum(1 for _ in t.iter(q('tbl')))!=1:continue
   selected.add(ti)
   if a.limit and len(selected)>=a.limit:break
  inv=invariant(root,selected)
  for ti,t in enumerate(root.iter(q('tbl'))):
   cap=t.find(q('tblPr')+'/'+q('tblCaption'));name=cap.get(q('val'))if cap is not None else ''
   if 'DivisionConnector'not in name:continue
   sg=sig(t);kind='split'if sg==SPLIT else 'return'if sg==RETURN else None
   if ti not in selected:skipped.append({'name':name,'signature':sg});continue
   if any((x.text or '').strip()for x in t.iter(q('t'))) or any(True for _ in t.iter(q('drawing'))) or any(x.get(A14)for x in t.iter(q('p'))):
    skipped.append({'name':name,'reason':'not entirely blank/unanchored connector'});continue
   tr=t.findall(q('tr'));grid=[int(x.get(q('w')))for x in t.find(q('tblGrid')).findall(q('gridCol'))];assert len(grid)==4 and len(tr)==2
   # Root/return collector is one diagonal pair in the one appropriate row.
   row_index=1 if kind=='split' else 0
   for j,row in enumerate(tr):
    rp=row.find(q('trPr'));ht=rp.find(q('trHeight'));height=440 if j==row_index else 40
    ht.set(q('val'),str(height));ht.set(q('hRule'),'exact')
    for tc in row.findall(q('tc')):
     for b in tc.find(q('tcPr')+'/'+q('tcBorders')):
      b.attrib.clear();b.set(q('val'),'nil')
     p=tc.find(q('p'));pp=p.find(q('pPr'));sp=pp.find(q('spacing'));sp.set(q('before'),'0');sp.set(q('after'),'0');sp.set(q('line'),str(height));sp.set(q('lineRule'),'exact')
   row=tr[row_index]
   for col in [1,2]:
    tc=row.findall(q('tc'))[col];p=tc.find(q('p'))
    flip=(col==2)if kind=='split'else(col==1)
    p.append(make_arrow(max(1,grid[col]-24)*635,340*635,flip,nextid));nextid+=1
   records.append({'caption':name,'kind':kind,'grid':grid,'arrow_ids':[nextid-2,nextid-1]});n+=1
   if a.limit and n>=a.limit:break
  assert content(root)==before and invariant(root,selected)==inv
  xml=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
  with ZipFile(a.output,'w')as w:
   w.comment=z.comment
   for i in z.infolist():w.writestr(copy.copy(i),xml if i.filename=='word/document.xml'else z.read(i.filename))
  with ZipFile(a.output)as w:assert w.testzip()is None and all(w.read(k)==z.read(k)for k in z.namelist()if k!='word/document.xml')
  rep={'source_sha':h(a.source.read_bytes()),'candidate_sha':h(a.output.read_bytes()),'connector_count':n,'records':records,'skipped':skipped,'content_invariant':True,'exact_outside_connector_invariant':inv,'other_zip_exact':True};a.output.with_suffix('.arrows.json').write_text(json.dumps(rep,indent=2));print(json.dumps({k:v for k,v in rep.items()if k not in ['records','skipped']}));print('skipped',len(skipped))
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('output',type=Path);p.add_argument('--limit',type=int,default=0);a=p.parse_args();assert a.source.resolve()!=a.output.resolve()and not a.output.exists();main(a)
