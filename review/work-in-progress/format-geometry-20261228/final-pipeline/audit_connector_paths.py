#!/usr/bin/env python3
"""Check every native split/merge axis and filled-tip path vs original blank connector signature.
The entire connector inventory is structurally verified; actual Word rendering is sampled separately."""
import argparse,json,hashlib,copy
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
from structural_audit_streaming import top_blocks
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';A='{http://schemas.openxmlformats.org/drawingml/2006/main}';WP='{http://schemas.openxmlformats.org/drawingml/2006/wordprocessingDrawing}';A14='{http://schemas.microsoft.com/office/word/2010/wordml}paraId';q=lambda n:W+n;H=lambda b:hashlib.sha256(b).hexdigest()
SPLIT=(((),('right',),(),()),(('right',),('top',),('top','right'),()))
RETURN=((('right',),('bottom',),('bottom','right'),()),((),('right',),(),()))
def sig(t):return tuple(tuple(tuple(E.QName(x).localname for x in tc.find(q('tcPr')+'/'+q('tcBorders'))if x.get(q('val'))not in ['nil','none'])if tc.find(q('tcPr')+'/'+q('tcBorders'))is not None else()for tc in tr.findall(q('tc')))for tr in t.findall(q('tr')))
def tables(f):
 with ZipFile(f)as z:
  D=[];allids=[]
  for block in top_blocks(z):
   allids.extend(int(x.get('id'))for x in block.iter(WP+'docPr')if (x.get('id')or'').isdigit())
   for t in block.iter(q('tbl')):
    c=t.find(q('tblPr')+'/'+q('tblCaption'))
    if c is None or 'DivisionConnector'not in c.get(q('val'),''):continue
    assert len(t.findall(q('tr')))==2 and all(len(tr.findall(q('tc')))==4 for tr in t.findall(q('tr')))
    assert not any(p.get(A14)for p in t.iter(q('p'))) and not any((p.text or '').strip()for p in t.iter(q('t')))
    assert sum(1 for _ in t.iter(q('p')))==8 and sum(1 for _ in t.iter(q('tbl')))==1
    D.append(copy.deepcopy(t))
  return allids,D
def grid(t):return tuple(int(x.get(q('w')))for x in t.find(q('tblGrid')))
def path_data(cell):
 ps=list(cell.iter(A+'path'));assert ps
 def points(p):return [(int(x.get('x')),int(x.get('y')))for x in p.iter(A+'pt')]
 return [(p.get('fill'),p.get('stroke'),int(p.get('w')),int(p.get('h')),points(p))for p in ps]
def main(a):
 s,old=tables(a.original);t,new=tables(a.changed);assert len(old)==len(new);records=[];ids=[]
 for i,(x,y)in enumerate(zip(old,new)):
  g=grid(x);assert g==grid(y);k='split'if sig(x)==SPLIT else'return'if sig(x)==RETURN else None;assert k;assert y.find(q('tblPr')+'/'+q('bidiVisual')).get(q('val'))=='1';rows=y.findall(q('tr'));rr=rows[1 if k=='split'else 0];shape_count=sum(1 for z in y.iter(WP+'docPr'));assert shape_count==(2 if k=='split' else 4)
  for c in [1,2]:
   pp=path_data(rr.findall(q('tc'))[c]);p=pp[0];assert p[0]=='none'and p[1]=='1';w,h=p[2:4];start,end=p[4];assert w==g[c]*635 and h==440*635
   if k=='split':
    assert start==(0,0)if c==1 else start==(w,0)
    assert len(pp)==2 and pp[1][0]=='norm'and pp[1][1]=='0';tip=pp[1][4][0];assert tip[0]==w-8500 if c==1 else tip[0]==8500;assert tip[1]==h-8500
   else:
    assert len(pp)==1;assert start==(w,0)if c==1 else start==(0,0);assert end==(0,h)if c==1 else end==(w,h)
    terminal=path_data(rows[1].findall(q('tc'))[c]);assert len(terminal)==2 and terminal[0][0]=='none'and terminal[1][0]=='norm'and terminal[1][1]=='0';edge=0 if c==1 else w
    assert terminal[0][4][0]==(edge,0)and terminal[1][4][0]==(edge,150*635-1500);assert terminal[1][4][-1][0]==edge
  if k=='split':assert rows[0].findall(q('tc'))[1].find(q('tcPr')+'/'+q('tcBorders')+'/'+q('right')).get(q('val'))=='single'
  d=[int(z.get('id'))for z in y.iter(WP+'docPr')];ids.extend(d);records.append({'index':i,'kind':k,'grid':g,'native_docPr_ids':d,'exact_axis_tip_direction':True})
 assert len(set(ids))==len(ids)
 allids=t;assert all(allids.count(i)==1 for i in ids)
 rep={'original_sha':H(a.original.read_bytes()),'changed_sha':H(a.changed.read_bytes()),'all_native_connector_paths_verified':True,'tables':len(new),'split':sum(x['kind']=='split'for x in records),'return':sum(x['kind']=='return'for x in records),'native_shapes':len(ids),'all_blank_cells_paragraphs_preserved':True,'no_duplicate_connector_docPr_ids':True,'records':records};a.report.write_text(json.dumps(rep,indent=2));print(json.dumps({k:v for k,v in rep.items()if k!='records'}))
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('original',type=Path);p.add_argument('changed',type=Path);p.add_argument('report',type=Path);main(p.parse_args())
