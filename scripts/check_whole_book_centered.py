#!/usr/bin/env python3
from zipfile import ZipFile
from lxml import etree as E
from pathlib import Path
import argparse,json,hashlib
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';W14='{http://schemas.microsoft.com/office/word/2010/wordml}';M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
DOC='word/document.xml';FN='word/footnotes.xml';EN='word/endnotes.xml'
FITCH={'EthicsFitch','QabliFitch','MainFitchContinuous','WaslFitchContinuous','WaslFitchThroughTen','WaslFitchTenToTwenty','WaslFitchTwentyToThirtyFive','ChapterTwoHalfFitch','ChapterTwoHalfParallelFitch','ObligationFitch','ObligationParallelFitch','EarlyFitchContinuous','QabliExhaustiveDivision','QabliDivisionConnector','QabliDivisionBranchProof','PropositionExhaustiveDivision','PropositionDivisionConnector','PropositionDivisionBranchProof','ContinuationExhaustiveDivision','ContinuationDivisionConnector','ContinuationDivisionBranchProof','EthicsRootExhaustiveDivision','EthicsRootDivisionConnector','EthicsRootDivisionBranches'}
def text(p):return ''.join(x.text or '' for x in p.iter(W+'t')).strip()
def style(p):
 x=p.find(W+'pPr/'+W+'pStyle');return x.get(W+'val') if x is not None else None
def cap(t):
 x=t.find(W+'tblPr/'+W+'tblCaption');return x.get(W+'val') if x is not None else None
def _attrs(e):
 return tuple(sorted((E.QName(k).localname,v) for k,v in e.attrib.items()))
def _unordered_props(e):
 if e is None:return None
 kids=[_unordered_props(x) for x in e]
 # Property containers such as tcPr tcBorders and tcMar are sets of named
 # properties for geometry purposes. repair_ooxml_schema_order may reorder
 # them into schema order without changing any geometric value.
 kids.sort(key=repr)
 return (E.QName(e).localname,_attrs(e),tuple(kids))
def geom(t):
 out=[cap(t)]
 g=t.find(W+'tblGrid')
 out.append(tuple((E.QName(x).localname,_attrs(x)) for x in g) if g is not None else ())
 for tr in t.findall(W+'tr'):
  row=[]
  for tc in tr.findall(W+'tc'):
   row.append(_unordered_props(tc.find(W+'tcPr')))
  out.append(tuple(row))
 return tuple(out)
def pairs(root):return [(p.get(W14+'paraId'),text(p)) for p in root.iter(W+'p') if p.get(W14+'paraId')]
def nonmath_runs(p):
 for r in p.iter(W+'r'):
  rp=r.find(W+'rPr')
  if rp is None:continue
  if any(E.QName(a).localname in {'oMath','oMathPara'} for a in rp.iterancestors()):continue
  rs=rp.find(W+'rStyle')
  # Footnote markers are intentionally smaller superscripts and must not be
  # counted as a second body-text size inside the paragraph.
  if rs is not None and rs.get(W+'val')=='FootnoteReference':continue
  yield rp
def main():
 ap=argparse.ArgumentParser();ap.add_argument('docx',type=Path);ap.add_argument('before',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
 with ZipFile(a.docx) as z,ZipFile(a.before) as b:
  root=E.fromstring(z.read(DOC),E.XMLParser(huge_tree=True));base=E.fromstring(b.read(DOC),E.XMLParser(huge_tree=True))
  assert pairs(root)==pairs(base)
  assert [E.tostring(x) for x in root.iter(M+'oMath')]==[E.tostring(x) for x in base.iter(M+'oMath')]
  bt=list(base.iter(W+'tbl'));ft=list(root.iter(W+'tbl'));assert len(bt)==len(ft),(len(bt),len(ft))
  for i,(x,y) in enumerate(zip(bt,ft)):
   assert text(x)==text(y),(i,'table text');assert geom(x)==geom(y),(i,cap(x),'table geometry')
  bad_align=[];bad_mixed=[];traditional=0;fitch_paras=0;bad_fitch=0;rails=0;intro_large=[];intro=False;visible_terms=[]
  for p in root.iter(W+'p'):
   t=text(p);sid=style(p);pid=p.get(W14+'paraId') or '';pr=p.find(W+'pPr');jc=pr.find(W+'jc') if pr is not None else None
   if 'Fitch' in t or 'فيتش' in t:visible_terms.append((DOC,pid,t[:160]))
   # Inner title page intentionally has its own alignments and four font families.
   # Whole-book Lotus/center rules start after this protected 700B5xxx block.
   if pid.startswith('700B5'):
    continue
   if t and (jc is None or jc.get(W+'val')!='center'):bad_align.append((pid,sid,t[:100]))
   if sid=='Heading1' and t=='المقدمة':intro=True
   elif intro and sid=='Heading1' and t!='المقدمة':intro=False
   sizes=[];fonts=[]
   for rp in nonmath_runs(p):
    sz=rp.find(W+'sz');rf=rp.find(W+'rFonts')
    if sz is not None:sizes.append(sz.get(W+'val'))
    if rf is not None:fonts.append(rf.get(W+'cs') or rf.get(W+'hAnsi') or rf.get(W+'ascii'))
   if len(set(sizes))>1:bad_mixed.append((p.get(W14+'paraId'),sid,t[:100],sorted(set(sizes))))
   traditional+=sum(1 for x in fonts if x=='Traditional Arabic')
   if intro and sid not in {'Heading1','Heading2','Heading3','TOCHeading'} and t and any(int(x)>30 for x in sizes if x and x.isdigit()):intro_large.append((p.get(W14+'paraId'),t[:100],sizes))
   inf=False
   for tbl in p.iterancestors(W+'tbl'):inf=cap(tbl) in FITCH;break
   if inf and t:
    fitch_paras+=1
    if jc is None or jc.get(W+'val')!='center':bad_fitch+=1
   if pr is not None and pr.find(W+'pBdr/'+W+'right') is not None:rails+=1
  assert not bad_align,bad_align[:10];assert not bad_mixed,bad_mixed[:10];assert traditional==0,traditional;assert not intro_large,intro_large[:10];assert fitch_paras>10000 and bad_fitch==0,(fitch_paras,bad_fitch);assert rails>2000,rails
  notes={}
  for part in (FN,EN):
   if part not in z.namelist():continue
   rr=E.fromstring(z.read(part),E.XMLParser(huge_tree=True));bb=E.fromstring(b.read(part),E.XMLParser(huge_tree=True));assert [text(p) for p in rr.iter(W+'p')]==[text(p) for p in bb.iter(W+'p')]
   for p in rr.iter(W+'p'):
    tt=text(p);pid=p.get(W14+'paraId') or ''
    if 'Fitch' in tt or 'فيتش' in tt:visible_terms.append((part,pid,tt[:160]))
   count=0
   for p in rr.iter(W+'p'):
    if text(p):
     jc=p.find(W+'pPr/'+W+'jc');assert jc is not None and jc.get(W+'val')=='center';count+=1
   notes[part]=count
  assert not visible_terms,visible_terms[:20]
 report={'status':'verified','paragraph_text_and_ids_preserved':True,'math_preserved':True,'table_geometry_preserved':len(ft),'all_text_paragraphs_centered':True,'mixed_size_paragraphs':0,'traditional_arabic_direct_runs':0,'intro_large_body_overrides':0,'fitch_table_text_paragraphs':fitch_paras,'inline_fitch_right_rails':rails,'notes_centered':notes,'visible_fitch_terms':0,'sha256':hashlib.sha256(a.docx.read_bytes()).hexdigest()}
 a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(json.dumps(report,ensure_ascii=False))
if __name__=='__main__':main()
