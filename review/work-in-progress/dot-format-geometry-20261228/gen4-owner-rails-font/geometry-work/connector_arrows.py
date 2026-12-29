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
def make_arrow(px,py,leftward,idn,arrow=True,terminal=False):
 # Explicit native custom path + filled triangle, never flipH or headEnd/tailEnd.
 # Point order is physical device XY, independent of RTL paragraph mirroring.
 import math
 r=E.Element(q('r'));dr=E.SubElement(r,q('drawing'));i=E.SubElement(dr,WP+'inline',nsmap={'wp':WP[1:-1],'a':A[1:-1],'wps':S[1:-1]})
 for k in ('distT','distB','distL','distR'):i.set(k,'0')
 E.SubElement(i,WP+'extent',cx=str(px),cy=str(py));E.SubElement(i,WP+'effectExtent',l='0',t='0',r='0',b='0')
 E.SubElement(i,WP+'docPr',id=str(idn),name='Exhaustive division arrow '+str(idn));E.SubElement(i,WP+'cNvGraphicFramePr')
 g=E.SubElement(i,A+'graphic');gd=E.SubElement(g,A+'graphicData',uri=S[1:-1]);wsp=E.SubElement(gd,S+'wsp');E.SubElement(wsp,S+'cNvSpPr')
 pr=E.SubElement(wsp,S+'spPr');xf=E.SubElement(pr,A+'xfrm');E.SubElement(xf,A+'off',x='0',y='0');E.SubElement(xf,A+'ext',cx=str(px),cy=str(py))
 geom=E.SubElement(pr,A+'custGeom')
 for k in ('avLst','gdLst','ahLst','cxnLst'):E.SubElement(geom,A+k)
 E.SubElement(geom,A+'rect',l='0',t='0',r=str(px),b=str(py));pl=E.SubElement(geom,A+'pathLst')
 def pt(pa,k,xy):
  e=E.SubElement(pa,A+k);E.SubElement(e,A+'pt',x=str(round(xy[0])),y=str(round(xy[1])))
 if terminal:
  # Two native half-paths form a single downward arrow at the common center.
  edge=px if leftward else 0;inside=edge-24000 if leftward else edge+24000
  pa=E.SubElement(pl,A+'path',w=str(px),h=str(py),fill='none',stroke='1',extrusionOk='0');pt(pa,'moveTo',(edge,0));pt(pa,'lnTo',(edge,py-44000))
  pa=E.SubElement(pl,A+'path',w=str(px),h=str(py),fill='norm',stroke='0',extrusionOk='0');pt(pa,'moveTo',(edge,py-1500));pt(pa,'lnTo',(inside,py-44000));pt(pa,'lnTo',(edge,py-44000));E.SubElement(pa,A+'close')
 else:
  start=(px,0)if leftward else(0,0);end=(8500,py-8500)if leftward else(px-8500,py-8500)
  if not arrow:end=(0,py)if leftward else(px,py)
  dx=end[0]-start[0];dy=end[1]-start[1];length=math.hypot(dx,dy);ux=dx/length;uy=dy/length;alen=44000;half=21000
  base=(end[0]-alen*ux,end[1]-alen*uy);tri1=(base[0]-half*uy,base[1]+half*ux);tri2=(base[0]+half*uy,base[1]-half*ux)
  pa=E.SubElement(pl,A+'path',w=str(px),h=str(py),fill='none',stroke='1',extrusionOk='0');pt(pa,'moveTo',start);pt(pa,'lnTo',base if arrow else end)
  if arrow:
   pa=E.SubElement(pl,A+'path',w=str(px),h=str(py),fill='norm',stroke='0',extrusionOk='0');pt(pa,'moveTo',end);pt(pa,'lnTo',tri1);pt(pa,'lnTo',tri2);E.SubElement(pa,A+'close')
 sf=E.SubElement(pr,A+'solidFill');E.SubElement(sf,A+'srgbClr',val='000000');ln=E.SubElement(pr,A+'ln',w='6500',cap='flat');sf=E.SubElement(ln,A+'solidFill');E.SubElement(sf,A+'srgbClr',val='000000')
 E.SubElement(wsp,S+'bodyPr');return r
def sig(t):
 return tuple(tuple(tuple(E.QName(x).localname for x in tc.find(q('tcPr')+'/'+q('tcBorders')) if x.get(q('val'))not in ['nil','none']) if tc.find(q('tcPr')+'/'+q('tcBorders'))is not None else () for tc in tr.findall(q('tc')))for tr in t.findall(q('tr')))
def content(t):
 # Full native proof content invariant incl IDs, text, math, fields, relationships. New arrow shapes intentionally ignored.
 digest=hashlib.sha256();count=0
 for p in t.iter(q('p')):
  row=(p.get(A14),tuple((x.tag,x.text,tuple(sorted(x.attrib.items())))for x in p.iter() if x.tag in [q('t'),q('instrText'),q('footnoteReference')]))
  b=repr(row).encode('utf-8');digest.update(len(b).to_bytes(8,'big'));digest.update(b);count+=1
 return (count,digest.hexdigest())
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
  root=E.fromstring(z.read('word/document.xml'));before=content(root);ids=[int(e.get('id'))for e in root.iter(WP+'docPr') if (e.get('id')or '').isdigit()];nextid=max(ids+[0])+1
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
   # All blank cells/paragraphs retained. Set geometry explicitly so the
   # two native arms meet at the same cell boundary, without Normal-style
   # inherited RTL/first-line spacing or cell padding causing a gap.
   # Explicit RTL cell sequence required for identical physical connector orientation in Word/LibreOffice.
   tp=t.find(q('tblPr'));bv=tp.find(q('bidiVisual'))
   if bv is None:bv=E.Element(q('bidiVisual'));tp.insert(0,bv)
   bv.set(q('val'),'1')
   row_index=1 if kind=='split' else 0
   for j,row in enumerate(tr):
    rp=row.find(q('trPr'));ht=rp.find(q('trHeight'));height=440 if j==row_index else 150
    ht.set(q('val'),str(height));ht.set(q('hRule'),'exact')
    for ci,tc in enumerate(row.findall(q('tc'))):
     cp=tc.find(q('tcPr'));borders=cp.find(q('tcBorders'))
     for b in borders:
      b.attrib.clear();b.set(q('val'),'nil')
     mar=cp.find(q('tcMar'))
     if mar is None:mar=E.SubElement(cp,q('tcMar'))
     for k in ('top','left','bottom','right','start','end'):
      mnode=mar.find(q(k));mnode=E.SubElement(mar,q(k))if mnode is None else mnode;mnode.set(q('w'),'0');mnode.set(q('type'),'dxa')
     va=cp.find(q('vAlign'));va=E.SubElement(cp,q('vAlign'))if va is None else va;va.set(q('val'),'center')
     p=tc.find(q('p'));pp=p.find(q('pPr'));sp=pp.find(q('spacing'));sp.set(q('before'),'0');sp.set(q('after'),'0');sp.set(q('line'),str(height));sp.set(q('lineRule'),'exact')
     for k in ('bidi','contextualSpacing'):
      pnode=pp.find(q(k));pnode=E.SubElement(pp,q(k))if pnode is None else pnode;pnode.set(q('val'),'0')
     ind=pp.find(q('ind'));ind=E.SubElement(pp,q('ind'))if ind is None else ind
     for k in ('left','right','start','end','firstLine','hanging'):ind.set(q(k),'0')
     jc=pp.find(q('jc'));jc=E.SubElement(pp,q('jc'))if jc is None else jc;jc.set(q('val'),'center')
     if kind=='split' and j!=row_index and ci==1:
      # Shared short vertical trunk at exact inter-cell boundary.
      b=borders.find(q('right'));b.set(q('val'),'single');b.set(q('sz'),'4');b.set(q('color'),'000000');b.set(q('space'),'0')
   row=tr[row_index]
   for col in [1,2]:
    tc=row.findall(q('tc'))[col];p=tc.find(q('p'))
    # RTL table rendering places source middle col1 on physical right.
    # Explicit XY path avoids Word/LibreOffice flipH and arrow-end divergence.
    flip=(col==2)if kind=='split'else(col==1)
    p.append(make_arrow(max(1,grid[col])*635,440*635,flip,nextid,arrow=kind=='split'));nextid+=1
   if kind=='return':
    for col in [1,2]:
     p=tr[1].findall(q('tc'))[col].find(q('p'));p.append(make_arrow(max(1,grid[col])*635,150*635,col==2,nextid,terminal=True));nextid+=1
   records.append({'caption':name,'kind':kind,'grid':grid,'arrow_ids':list(range(nextid-(4 if kind=='return'else 2),nextid))});n+=1
   if a.limit and n>=a.limit:break
  assert content(root)==before and invariant(root,selected)==inv
  xml=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
  del root;import gc;gc.collect()
  with ZipFile(a.output,'w')as w:
   w.comment=z.comment
   for i in z.infolist():w.writestr(copy.copy(i),xml if i.filename=='word/document.xml'else z.read(i.filename))
  with ZipFile(a.output)as w:assert w.testzip()is None and all(w.read(k)==z.read(k)for k in z.namelist()if k!='word/document.xml')
  rep={'source_sha':h(a.source.read_bytes()),'candidate_sha':h(a.output.read_bytes()),'connector_count':n,'records':records,'skipped':skipped,'content_invariant':True,'exact_outside_connector_invariant':inv,'other_zip_exact':True};a.output.with_suffix('.arrows.json').write_text(json.dumps(rep,indent=2));print(json.dumps({k:v for k,v in rep.items()if k not in ['records','skipped']}));print('skipped',len(skipped))
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('output',type=Path);p.add_argument('--limit',type=int,default=0);a=p.parse_args();assert a.source.resolve()!=a.output.resolve()and not a.output.exists();main(a)
