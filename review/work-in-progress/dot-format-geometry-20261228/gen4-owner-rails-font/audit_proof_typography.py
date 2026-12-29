#!/usr/bin/env python3
"""Independent exhaustive proof run/cell typography audit for latest owner override.
Actual native logical proof tables and paragraph rails, including custom caption
families and unnamed actual rail tables. No 11.5pt rendered text outside notes.
"""
import argparse,hashlib,json,sys,collections
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'format-work'))
from proof_typography import W,M,q,A14,val,child,caption,ps,proof_tables,proof_para,txt,note_marker,is_math_symbol_run,is_drawing_text,BODY_LATIN,BODY_ARABIC,NOTE,BODY_LINE,SPACING
from structural_audit_streaming import top_blocks
H=lambda b:hashlib.sha256(b).hexdigest()
def face(rp):
 rf=child(rp,'rFonts');return {k:val(rf,k)for k in ['ascii','hAnsi','cs','eastAsia']}
def valp(rp,k):return val(child(rp,k))
def main(a):
 proofcount=collections.Counter();caps=collections.Counter();errors=[];other23=[];protected=[];unknown=set();scopeids=[];seen_tables=set();seen_cells=set();seen_rows=set();note_errors=[];N=0
 def check(rp,where,math=False):
  if rp is None:errors.append([where,'missing direct proof run typography']);return
  expected={'sz':str(BODY_LATIN),'szCs':str(BODY_ARABIC),'b':'0','bCs':'0','spacing':str(SPACING)}
  for k,v in expected.items():
   if valp(rp,k)!=v:errors.append([where,k,valp(rp,k),v])
  fs=face(rp)
  if not math and any(v!='Amiri'for v in fs.values()):errors.append([where,'face',fs])
  if child(rp,'fitText')is not None or child(rp,'w')is not None or child(rp,'kern')is not None:errors.append([where,'shrink/scale/kern override remains'])
 with ZipFile(a.src)as z:
  for block in top_blocks(z):
   tables,ci,un=proof_tables(block);caps.update(ci);unknown.update(un);proofcount['native_proof_tables']+=len(tables);proofps=set();
   for p in block.iter(q('p')):
    if proof_para(p,tables):
     proofps.add(p);proofcount['native_proof_text_paragraphs']+=1;aid=p.get(A14);where=aid or f'block{N}/unnumbered';scopeids.append(aid)if aid else None;pp=child(p,'pPr');check(child(pp,'rPr'),where+'/paragraph mark');sp=child(pp,'spacing')
     if val(sp,'line')!=str(BODY_LINE)or val(sp,'lineRule')!='atLeast':errors.append([where,'proof line height',val(sp,'line'),val(sp,'lineRule')])
     for j,r in enumerate(p.iter(q('r'))):
      if not txt(r).strip()or note_marker(r)or any(x.tag.startswith(M)for x in r.iterancestors()if isinstance(x.tag,str))or any(x.tag in [q('drawing'),q('pict'),q('txbxContent')]for x in r.iterancestors()):continue
      math=is_math_symbol_run(r);check(child(r,'rPr'),where+f'/run{j}',math);proofcount['proof_text_runs_checked']+=1
      if math:proofcount['math_symbol_font_runs_preserved']+=1
     tc=next(p.iterancestors(q('tc')),None)
     if tc is not None:
      if tc not in seen_cells:
       seen_cells.add(tc);proofcount['native_proof_text_cells_checked']+=1;cp=child(tc,'tcPr')
       if child(cp,'noWrap')is not None or child(cp,'tcFitText')is not None:errors.append([where,'cell shrink or nowrap remains'])
      tr=next(p.iterancestors(q('tr')),None)
      if tr is not None and tr not in seen_rows:
       seen_rows.add(tr);proofcount['native_proof_text_rows_checked']+=1;ht=child(child(tr,'trPr'),'trHeight')
       if val(ht,'hRule')=='exact':errors.append([where,'exact-height text row'])
   # Independent direct 11.5pt usage scan of all rendered text runs (ordinary and special).
   for p in block.iter(q('p')):
    for r in p.findall(q('r')):
     if not txt(r).strip():continue
     rp=child(r,'rPr');a0=valp(rp,'sz');b0=valp(rp,'szCs')
     if str(NOTE)not in (a0,b0):continue
     if note_marker(r):protected.append([p.get(A14),'note reference',a0,b0]);continue
     other23.append([p.get(A14),ps(p),caption(next(p.iterancestors(q('tbl')),None))if next(p.iterancestors(q('tbl')),None)is not None else'body',txt(r)[:100],a0,b0])
   N+=1
   if N%5000==0:print('proof typography blocks audited',N,flush=True)
   # Do not retain DOM table/row/cell objects across streamed top-level blocks.
   seen_cells.clear();seen_rows.clear()
  for name in ('word/footnotes.xml','word/endnotes.xml'):
   if name not in z.namelist():continue
   r=E.fromstring(z.read(name))
   for p in r.iter(q('p')):
    if not txt(p).strip():continue
    proofcount['note_text_paragraphs_checked']+=1
    for rr in [child(child(p,'pPr'),'rPr')]+[child(x,'rPr')for x in p.iter(q('r'))if txt(x).strip()or child(x,'footnoteRef')is not None or child(x,'endnoteRef')is not None]:
     if valp(rr,'sz')!=str(NOTE)or valp(rr,'szCs')!=str(NOTE)or any(v!='Amiri'for v in face(rr).values()):note_errors.append([name,p.get(A14),valp(rr,'sz'),valp(rr,'szCs'),face(rr)])
     proofcount['note_text_runs_and_marks_checked']+=1
  st=E.fromstring(z.read('word/styles.xml'));sty={val(s,'styleId'):s for s in st.findall(q('style'))};styles={}
  for name,sz,cs in [('Normal',BODY_LATIN,BODY_ARABIC),('FootnoteText',NOTE,NOTE),('FootnoteTextChar',NOTE,NOTE),('FootnoteReference',NOTE,NOTE)]:
   if name not in sty:continue
   rp=child(sty[name],'rPr');styles[name]={'sz':valp(rp,'sz'),'szCs':valp(rp,'szCs'),'face':face(rp)}
   if valp(rp,'sz')!=str(sz)or valp(rp,'szCs')!=str(cs)or any(v!='Amiri'for v in face(rp).values()):note_errors.append(['style',name,styles[name]])
 report={'source_docx_sha':H(a.src.read_bytes()),'proof_typography_pass':not errors and not other23 and not note_errors,'counts':dict(proofcount),'caption_inventory':dict(caps),'unclassified_nonproof_named_captions':sorted(unknown),'proof_anchor_count':len(set(scopeids)),'direct_non_note_rendered_11_5pt_runs':other23,'protected_footnote_reference_runs_11_5pt':protected,'note_errors':note_errors,'errors':errors,'styles':styles,'body_blocks':N};a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2));print(json.dumps({k:v for k,v in report.items()if k not in ('caption_inventory','direct_non_note_rendered_11_5pt_runs','protected_footnote_reference_runs_11_5pt','note_errors','errors')},ensure_ascii=False),flush=True);print('errors',len(errors),'non_note_23',len(other23),'note_errors',len(note_errors),flush=True);return 0 if report['proof_typography_pass']else 1
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('src',type=Path);p.add_argument('report',type=Path);raise SystemExit(main(p.parse_args()))
