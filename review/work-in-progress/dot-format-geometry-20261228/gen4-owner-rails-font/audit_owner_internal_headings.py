#!/usr/bin/env python3
"""Verify all explicitly owner-demoted Qabli/internal labels are Normal regular, and exact H3 inventory across formatting."""
import argparse,json,hashlib
from pathlib import Path
from zipfile import ZipFile
from collections import Counter
from structural_audit_streaming import top_blocks
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId';q=lambda n:W+n
H=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def inspect(path,wanted):
 out={};h3={};counts=Counter();bad=[]
 with ZipFile(path)as z:
  for b in top_blocks(z):
   for p in b.iter(q('p')):
    a=p.get(A);pp=p.find(q('pPr'));sty=pp.find(q('pStyle'))if pp is not None else None;sv=sty.get(q('val'))if sty is not None else 'Normal';text=''.join(x.text or '' for x in p.iter(q('t')))
    if sv=='Heading3':h3[a]=text
    if a not in wanted:continue
    assert a not in out
    outline=pp.find(q('outlineLvl'))if pp is not None else None;out[a]=(sv,outline.get(q('val'))if outline is not None else None,text)
    counts['labels']+=1
    for r in p.iter(q('r')):
     if not any((x.text or'').strip()for x in r.iter(q('t'))):continue
     rp=r.find(q('rPr'));font=rp.find(q('rFonts'))if rp is not None else None
     props={k:(rp.find(q(k)).get(q('val'))if rp is not None and rp.find(q(k))is not None else None)for k in('sz','szCs','b','bCs','spacing')}
     faces=[font.get(q(k))if font is not None else None for k in('ascii','hAnsi','cs','eastAsia')]
     counts['text_runs']+=1
     if props!={'sz':'24','szCs':'27','b':'0','bCs':'0','spacing':'-8'} or faces!=['Amiri']*4:bad.append([a,props,faces])
 return out,h3,counts,bad
def main(a):
 p=json.loads(a.qabli.read_text());i=json.loads(a.internal.read_text());wanted={x['anchor']for x in p['changes']}|{x['id']for x in i['changes']};assert len(wanted)==212
 s,sh,sc,sb=inspect(a.source,wanted);f,fh,fc,fb=inspect(a.final,wanted)
 assert set(s)==wanted==set(f) and s==f and all(v[:2]==('Normal','9')for v in f.values()) and sh==fh and not fb
 assert len([x for x in fh.values()if x.strip()=='إشارة توضيح برهان'])==60
 rep={'source_sha':H(a.source),'formatted_sha':H(a.final),'all_212_labels_exact_text_normal_outline9':True,'actual_label_runs_regular_amiri_body':fc['text_runs'],'targeted_H3_count':0,'actual_total_H3':len(fh),'all_original_heading3_texts_and_ids_exact':True,'exact_proof_explanation_H3':60,'errors':[],'pass':True};a.report.write_text(json.dumps(rep,ensure_ascii=False,indent=2));print(json.dumps(rep,ensure_ascii=False))
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('final',type=Path);p.add_argument('report',type=Path);p.add_argument('--qabli',type=Path,default=Path('final-format-work/gen4-rail-repair/11-owner-title-QABLI-OVERALL-STAGED.docx.report.json'));p.add_argument('--internal',type=Path,default=Path('global-audit/owner-style-20261229/internal-headings-report.json'));main(p.parse_args())
