#!/usr/bin/env python3
"""Canonical OOXML sequence for native blank connector formatting properties.
Only touches presentation property order and duplicate equivalent zero margins,
never the shape paths, table/paragraph counts, visible text, or adjacent proofs."""
import argparse,copy,hashlib,json
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId';WP='{http://schemas.openxmlformats.org/drawingml/2006/wordprocessingDrawing}';q=lambda n:W+n;H=lambda b:hashlib.sha256(b).hexdigest()
PORDER='pStyle keepNext keepLines pageBreakBefore framePr widowControl numPr suppressLineNumbers pBdr shd tabs suppressAutoHyphens kinsoku wordWrap overflowPunct topLinePunct autoSpaceDE autoSpaceDN bidi adjustRightInd snapToGrid spacing ind contextualSpacing mirrorIndents suppressOverlap jc textDirection textAlignment textboxTightWrap outlineLvl divId cnfStyle rPr sectPr pPrChange'.split()
CORDER='cnfStyle tcW gridSpan hMerge vMerge tcBorders shd noWrap tcMar textDirection tcFitText vAlign hideMark headers cellIns cellDel cellMerge tcPrChange'.split()
def order(e,names):
 before=list(e);rr={q(x):i for i,x in enumerate(names)};after=sorted(before,key=lambda x:rr.get(x.tag,len(rr)))
 if before!=after:
  for x in before:e.remove(x)
  for x in after:e.append(x)
def main(a):
 with ZipFile(a.src) as z:
  raw=z.read('word/document.xml');r=E.fromstring(raw);before=H(E.tostring(r,method='c14n'));records=[]
  for t in r.iter(q('tbl')):
   cap=t.find(q('tblPr')+'/'+q('tblCaption'))
   if cap is None or 'DivisionConnector'not in cap.get(q('val'),''):continue
   draws=[x for x in t.iter(WP+'docPr')if (x.get('name')or'').startswith('Exhaustive division arrow ')]
   if not draws:continue
   assert len(t.findall(q('tr')))==2 and all(len(tr.findall(q('tc')))==4 for tr in t.findall(q('tr')))
   assert not any(x.get(A)for x in t.iter(q('p'))) and not any((x.text or '').strip()for x in t.iter(q('t')))
   old=copy.deepcopy(t)
   for tc in t.iter(q('tc')):
    cp=tc.find(q('tcPr'));mar=cp.find(q('tcMar'))
    for k in ('start','end'):
     x=mar.find(q(k));
     if x is not None:assert x.get(q('w'))=='0';mar.remove(x)
    order(mar,['top','left','bottom','right']);order(cp,CORDER)
    for p in tc.findall(q('p')):
     pp=p.find(q('pPr'));ind=pp.find(q('ind'))
     if ind is not None and ind.get(q('hanging'))=='0':ind.attrib.pop(q('hanging'))
     order(pp,PORDER)
   def preserved(x):return [(p.tag,p.text,tuple(sorted(p.attrib.items())))for p in x.iter()if p.tag in [q('t'),q('r'),q('drawing'),WP+'docPr']]
   assert preserved(t)==preserved(old)
   records.append((t,old))
  assert records
  xml=E.tostring(r,encoding='UTF-8',xml_declaration=True,standalone=True)
  for t,old in records:t.getparent().replace(t,old)
  assert H(E.tostring(r,method='c14n'))==before
  with ZipFile(a.dst,'w')as w:
   w.comment=z.comment
   for i in z.infolist():w.writestr(copy.copy(i),xml if i.filename=='word/document.xml'else z.read(i.filename))
  with ZipFile(a.dst)as w:assert w.testzip()is None and all(w.read(k)==z.read(k)for k in z.namelist()if k!='word/document.xml')
  rep={'source_sha':H(a.src.read_bytes()),'candidate_sha':H(a.dst.read_bytes()),'connector_tables':len(records),'exact_inverse':before,'only_blank_connector_pPr_tcPr_order_zero_margins':True,'native_paths_and_content_unchanged':True,'other_zip_parts_exact':True};a.dst.with_suffix('.connector-schema.json').write_text(json.dumps(rep,indent=2));print(json.dumps(rep))
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('src',type=Path);p.add_argument('dst',type=Path);a=p.parse_args();assert not a.dst.exists();main(a)
