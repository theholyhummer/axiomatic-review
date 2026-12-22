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
def val(node,key):
 x=node.find(W+key)
 return x.get(W+'val') if x is not None else None

def verify_native_footnotes(package,body,notes,prior_body,prior):
 from normalize_footnote_layout import FONT,GAP,normalize_sections,on
 from normalize_whole_book_centered import native_footnote_bindings
 from copy import deepcopy
 assert native_footnote_bindings(body,notes)==native_footnote_bindings(prior_body,prior),'native footnote links or payload changed'
 ids=[n.get(W+'id') for n in notes.findall(W+'footnote') if int(n.get(W+'id'))>0]
 refs=list(body.iter(W+'footnoteReference'))
 assert ids==[str(i) for i in range(1,len(ids)+1)] and ids==[x.get(W+'id') for x in refs]
 for x in refs:
  assert x.get(W+'customMarkFollows') in (None,'0','false')
  r=x.getparent().find(W+'rPr')
  assert val(r,'rStyle')=='FootnoteReference' and val(r,'vertAlign')=='superscript'
  assert val(r,'sz')==val(r,'szCs')=='24' and r.find(W+'rFonts').get(W+'cs')==FONT
 assert all(sum(n.get(W+'type')==kind for n in notes.findall(W+'footnote'))==1
            for kind in ('separator','continuationSeparator'))
 def f(p,explicit_direction=True):
  assert p is not None and val(p,'sz')==val(p,'szCs')=='24' and val(p,'color')=='000000'
  assert p.find(W+'rFonts').get(W+'cs')==FONT and (not explicit_direction or on(p.find(W+'rtl')))
 for note in notes.findall(W+'footnote'):
  nid=note.get(W+'id');kind=note.get(W+'type')
  if kind in ('separator','continuationSeparator'):
   assert len(list(note.iter(W+kind)))==1
  else:
   assert len(list(note.iter(W+'footnoteRef')))==1
  for p in note.iter(W+'p'):
   props=p.find(W+'pPr')
   assert len(p.findall(W+'pPr'))==1 and on(props.find(W+'bidi')) and val(props,'jc')=='start',nid
   if not kind:assert val(props,'pStyle')=='FootnoteText',nid
   for run in p.findall(W+'r'):
    if run.find(W+'t') is not None or run.find(W+'footnoteRef') is not None:
     f(run.find(W+'rPr'))
    if run.find(W+'footnoteRef') is not None:
     rp=run.find(W+'rPr')
     assert val(rp,'rStyle')=='FootnoteReference' and val(rp,'vertAlign')=='superscript'
 styles=E.fromstring(package.read('word/styles.xml'),E.XMLParser(huge_tree=True))
 byid={st.get(W+'styleId'):st for st in styles.findall(W+'style')}
 assert on(byid['Normal'].find(W+'pPr/'+W+'bidi'))
 st=byid['FootnoteText'];pp=st.find(W+'pPr')
 assert on(pp.find(W+'bidi')) and val(pp,'jc')=='start'
 f(st.find(W+'rPr'),False);ref=byid['FootnoteReference'].find(W+'rPr');f(ref,False)
 assert val(ref,'vertAlign')=='superscript'
 settings=E.fromstring(package.read('word/settings.xml'),E.XMLParser(huge_tree=True))
 fp=settings.find(W+'footnotePr')
 assert fp is not None and val(fp,'numFmt')=='decimal' and val(fp,'pos')=='pageBottom'
 section_layout=E.Element(W+'body')
 for section in body.iter(W+'sectPr'):section_layout.append(deepcopy(section))
 rows=normalize_sections(section_layout)
 assert rows and all(x['bottom_before']-x['footer']>=GAP for x in rows)
 return len(ids)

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
  from normalize_whole_book_centered import front_matter_bounds,intro_numbering_level,NUMBERING
  paragraphs=list(root.iter(W+'p'))
  front_start, first_qabli=front_matter_bounds(paragraphs)
  from review_running_topic_headers import verify_running_topics
  running_topic_count=verify_running_topics(z,root)
  from review_intro_drop_cap import verify as verify_intro_cap, CAP as INTRO_CAP
  intro_drop_cap_count=verify_intro_cap(root)
  assert intro_drop_cap_count==verify_intro_cap(base)
  from review_kant_photo import verify as verify_kant_photo
  photo=verify_kant_photo(root,z)
  assert photo==verify_kant_photo(base,b)
  if not photo:
   from review_kant_portrait import verify as verify_kant_portrait
   assert verify_kant_portrait(root)==verify_kant_portrait(base)
  level=intro_numbering_level(root,E.fromstring(z.read(NUMBERING)))
  assert val(level,'suff')=='space', 'numbered introduction heading suffix must be a space'
  for i,p in enumerate(paragraphs):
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
   if intro and not (pid==INTRO_CAP and intro_drop_cap_count==1) and sid not in {'Heading1','Heading2','Heading3','TOCHeading'} and t and any(int(x)>30 for x in sizes if x and x.isdigit()):intro_large.append((p.get(W14+'paraId'),t[:100],sizes))
   inf=False
   for tbl in p.iterancestors(W+'tbl'):inf=cap(tbl) in FITCH;break
   if front_start <= i < first_qabli:
    border=p.find(W+'pPr/'+W+'pBdr')
    assert not inf and (border is None or all(side.tag==W+'top' for side in border)), (pid,'unexpected Fitch in front matter')
    if pid=='3CDC7503':assert val(pr,'keepLines')=='1', (pid,'heading may split across pages')
    if pid=='5502E895':assert border is None, (pid,'duplicate introductory title rule')
   if inf and t:
    fitch_paras+=1
    if jc is None or jc.get(W+'val')!='center':bad_fitch+=1
   if pr is not None and pr.find(W+'pBdr/'+W+'right') is not None:rails+=1
  assert not bad_align,bad_align[:10];assert not bad_mixed,bad_mixed[:10];assert traditional==0,traditional;assert not intro_large,intro_large[:10];assert fitch_paras>10000 and bad_fitch==0,(fitch_paras,bad_fitch);assert rails>2000,rails
  notes={}
  for part in (FN,EN):
   if part not in z.namelist():continue
   rr=E.fromstring(z.read(part),E.XMLParser(huge_tree=True));bb=E.fromstring(b.read(part),E.XMLParser(huge_tree=True))
   for p in rr.iter(W+'p'):
    tt=text(p);pid=p.get(W14+'paraId') or ''
    if 'Fitch' in tt or 'فيتش' in tt:visible_terms.append((part,pid,tt[:160]))
   if part==FN:
    notes[part]=verify_native_footnotes(z,root,rr,base,bb)
   else:
    assert [text(p) for p in rr.iter(W+'p')]==[text(p) for p in bb.iter(W+'p')]
    count=0
    for p in rr.iter(W+'p'):
     if text(p):
      jc=p.find(W+'pPr/'+W+'jc');assert jc is not None and jc.get(W+'val')=='center';count+=1
    notes[part]=count
  assert not visible_terms,visible_terms[:20]
 report={'status':'verified','running_topic_anchors':running_topic_count,'paragraph_text_and_ids_preserved':True,'math_preserved':True,'table_geometry_preserved':len(ft),'all_text_paragraphs_centered':True,'mixed_size_paragraphs':0,'traditional_arabic_direct_runs':0,'intro_large_body_overrides':0,'intro_drop_cap_count':intro_drop_cap_count,'fitch_table_text_paragraphs':fitch_paras,'inline_fitch_right_rails':rails,'front_matter_without_fitch':True,'native_footnotes_rtl_start':notes.get(FN,0),'endnotes_centered':notes.get(EN,0),'visible_fitch_terms':0,'sha256':hashlib.sha256(a.docx.read_bytes()).hexdigest()}
 a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(json.dumps(report,ensure_ascii=False))
if __name__=='__main__':main()
