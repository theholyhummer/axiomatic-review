#!/usr/bin/env python3
"""Extract 6 already-published native opener block groups from exact final Word for visual-only inspection."""
import pathlib,sys,hashlib,json,copy
from zipfile import ZipFile
from lxml import etree as E
from structural_audit_streaming import top_blocks
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';WP='{http://schemas.openxmlformats.org/drawingml/2006/wordprocessingDrawing}';A14='{http://schemas.microsoft.com/office/word/2010/wordml}paraId';q=lambda n:W+n
src,opener_report,dst=map(pathlib.Path,sys.argv[1:4]);rows=json.loads(opener_report.read_text())['openers'];assert [x['roman']for x in rows]==list('I II III IV V VI'.split());want={x['opener_anchor']:x for x in rows};parts=[];sec=None
with ZipFile(src)as z:
 with z.open('word/document.xml')as f:
  _,old_root=next(E.iterparse(f,events=('start',)));root=E.Element(old_root.tag,nsmap=old_root.nsmap);root.attrib.update(old_root.attrib)
 body=E.SubElement(root,q('body'));remaining=0;records=[]
 for b in top_blocks(z):
  if b.tag==q('sectPr'):sec=copy.deepcopy(b);continue
  k=b.get(A14)
  if k in want:
   assert remaining==0;remaining=4;records.append({'roman':want[k]['roman'],'opener_anchor':k,'portrait_right':want[k]['portrait_right'],'original_native_block_c14n_sha256':[]})
  if remaining:
   records[-1]['original_native_block_c14n_sha256'].append(hashlib.sha256(E.tostring(b,method='c14n',exclusive=True)).hexdigest());body.append(copy.deepcopy(b));remaining-=1
 assert len(records)==6 and len(body)==24 and sec is not None
 # Only suppress opening break before first extracted page. Subsequent actual chapter boundaries remain.
 firstbreak=body[0].find(q('pPr')+'/'+q('pageBreakBefore'))
 if firstbreak is not None:firstbreak.set(q('val'),'0')
 body.append(sec);xml=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
 with ZipFile(dst,'w')as w:
  w.comment=z.comment
  for info in z.infolist():w.writestr(copy.copy(info),xml if info.filename=='word/document.xml'else z.read(info.filename))
report={'source_sha':hashlib.sha256(src.read_bytes()).hexdigest(),'opener_report_sha':hashlib.sha256(opener_report.read_bytes()).hexdigest(),'excerpt_sha':hashlib.sha256(dst.read_bytes()).hexdigest(),'six_opener_native_groups_exact':records,'only_visual_extraction_first_page_break_suppressed':True};dst.with_suffix('.native-opener-extraction.json').write_text(json.dumps(report,indent=2));print(json.dumps(report))
