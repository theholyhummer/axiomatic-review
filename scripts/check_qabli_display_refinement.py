import sys,hashlib
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
from io import BytesIO
from apply_qabli_circular_displays import restore_source_tables_for_replay,tables,W,P,C,DOC,chart_parts,dump
from refine_qabli_circular_displays import refined_asset,series_values,S,A
asset=Path('assets/qabli-circular-displays.zip');old,new=sys.argv[1:3]; data=[]
for src in (old,new):
 with ZipFile(src) as z:
  assert z.testzip() is None
  root=E.fromstring(z.read(DOC)); body=root.find(W+'body'); t=tables(body); print(src,[next(x.iter(P+'docPr')).get('name') for x in t.values()]);
  x,drop=restore_source_tables_for_replay(root,z,asset);data.append((E.tostring(root,method='c14n'),{k:hashlib.sha256(x[k]).hexdigest() for k in x},drop))
assert data[0]==data[1]
with ZipFile(old) as x,ZipFile(new) as y:
 assert x.namelist()==y.namelist()
 edits=[k for k in x.namelist() if x.read(k)!=y.read(k)]; assert set(edits)=={DOC,chart_parts(1)[0],chart_parts(1)[2],chart_parts(2)[0],chart_parts(2)[2]}; print('Only two editable chart/data parts and document frame XML differ')
 root=E.fromstring(y.read(DOC)); oldroot=E.fromstring(x.read(DOC)); b=tables(root.find(W+'body'));b0=tables(oldroot.find(W+'body'))
 for i in [1,2]:
  assert [t.text for t in b0[i].iter(W+'t')]==[t.text for t in b[i].iter(W+'t')]
  assert [n.attrib for n in b0[i].iter(P+'extent')]==[n.attrib for n in b[i].iter(P+'extent')]
  grid=[int(q.get(W+'w')) for q in b[i].find(W+'tblGrid')]; assert grid==[1900,6000,1900]
  cells=b[i].find(W+'tr').findall(W+'tc'); sub=cells[0].find(W+'tbl'); wsum=sum(int(q.get(W+'w')) for q in sub.find(W+'tblGrid'));m=cells[0].find(W+'tcPr/'+W+'tcMar');assert wsum+sum(int(m.find(W+k).get(W+'w')) for k in ('left','right'))<grid[0]
  assert len(sub.findall(W+'tr'))==i*4+1
  assert list(sub.find(W+'tblPr/'+W+'tblBorders'))
  oldchart=E.fromstring(x.read(chart_parts(i)[0]));chart=E.fromstring(y.read(chart_parts(i)[0]));assert [t.text for t in oldchart.iter(A+'t')]==[t.text for t in chart.iter(A+'t')]
  def font_sizes(r):
   return [dl.find(C+'txPr').find('.//'+A+'defRPr').get('sz') for ser in r.iter(C+'ser') if (dl:=ser.find(C+'dLbls')) is not None]
  assert font_sizes(oldchart)==font_sizes(chart)
  sc=chart.find('.//'+C+'scatterChart');defaults=sc.find(C+'dLbls');assert defaults.find(C+'dLblPos').get('val')=='ctr'
  assert defaults.find(C+'showVal').get('val')==defaults.find(C+'showLeaderLines').get('val')=='0'
  for ser in sc.findall(C+'ser'):
   dl=ser.find(C+'dLbls')
   if dl is None:continue
   point=dl.find(C+'dLbl'); assert point.find(C+'showVal').get('val')=='0'
   assert point.find(C+'dLblPos').get('val')==dl.find(C+'dLblPos').get('val')=='ctr'
   assert point.find(C+'txPr') is not None
   ml=point.find(C+'layout/'+C+'manualLayout');assert {E.QName(q).localname:q.get('val') for q in ml}=={'xMode':'factor','yMode':'factor','x':'0','y':'0'}
   for pp in dl.iter(A+'pPr'):assert pp.get('algn')=='ctr' and pp.get('rtl') in ('0','1')
   for bp in dl.iter(A+'bodyPr'):
    assert bp.get('anchor')=='ctr' and bp.get('anchorCtr')=='1'
    assert all(bp.get(k)=='0' for k in ('lIns','rIns','tIns','bIns'))
   assert dl.find(C+'showLeaderLines').get('val')=='0'
  with ZipFile(BytesIO(y.read(chart_parts(i)[2]))) as emb:
   assert emb.testzip() is None
   values={q.get('r'):q.findtext(S+'v') for q in E.fromstring(emb.read('xl/worksheets/sheet1.xml')).iter(S+'c')}; workbookchart=series_values(E.fromstring(emb.read('xl/charts/chart1.xml')))
   for ss,ws in zip(series_values(chart),workbookchart):
    for (p,v,col,start),(wp,wv,wcol,wstart) in zip(ss,ws):
     assert v==wv and col==wcol and start==wstart
     for j,num in enumerate(v):assert abs(float(values[f'{col}{start+j}'])-num)<1e-10
 print('Legend text and all chart labels, font sizes, native chart extents, exact workbook values, complete borders and safe width verified; chart, series and point center and zero label offsets verified')
a=refined_asset(asset).read();c=refined_asset(asset).read();assert a==c; print('deterministic asset SHA256',hashlib.sha256(a).hexdigest()); print('candidate',hashlib.sha256(Path(new).read_bytes()).hexdigest())
