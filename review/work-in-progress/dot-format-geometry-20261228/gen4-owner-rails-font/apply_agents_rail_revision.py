#!/usr/bin/env python3
"""Replace the four already-reviewed C0/C5 rail tables with exact latest AGENTS geometry.
Old tables include prior explicit cap pass; new tables retain only opening bars,
no terminal caps or separate inline rails. Source scope byte lock per table,
559 anchored text paragraphs exact and all content order exact, inverse/ZIP exact.
"""
import argparse,copy,hashlib,json
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
from fix_c0_c5_rails import TARGETS,ids,cn,semantic_events,visible,connector_inventory,q,A,H
here=Path(__file__).resolve().parent;base=here.parent
def main(a):
 assert H(a.src.read_bytes())==a.source_sha and not a.out.exists();report=json.loads((here/'C0-C5-AGENTS-rails-STAGED.rails-report.json').read_text());assert report['agents_inline_and_opening_bar_rule_applied']and report['all_559_anchored_native_p_xml_exact'];caprep=json.loads((base/'03-ethics-C0-C5-caps-STAGED.caps-report.json').read_text());capsha={x['anchor']:x['new_sha']for x in caprep['scope_table_locks']};pairs=[];records=[]
 with ZipFile(a.src)as z:
  raw=z.read('word/document.xml');dst=raw
  for k in TARGETS:
   of=base/f'03-ethics-C0-C5-caps-STAGED.{k}.new-cap-table.xml'if k in capsha else base/f'{k}.new-table.xml';nf=here/f'{k}.new-table.xml';old=of.read_bytes();new=nf.read_bytes();nr=next(x for x in report['scopes']if x['anchor']==k);assert H(new)==nr['new_raw_sha'];assert H(old)==(capsha[k]if k in capsha else next(x['new_raw_sha']for x in json.loads((base/'C0-C5-rails-STAGED.rails-report.json').read_text())['scopes']if x['anchor']==k));assert dst.count(old)==1,(k,'source exact native table lock drift');assert dst.count(new)==0
   o=E.fromstring(old);n=E.fromstring(new);assert ids(o)==ids(n)and [cn(p)for p in o.iter(q('p'))if p.get(A)]==[cn(p)for p in n.iter(q('p'))if p.get(A)]and semantic_events(o)==semantic_events(n)and visible(o)==visible(n)and connector_inventory(o)==connector_inventory(n)
   idx=dst.index(old);dst=dst[:idx]+new+dst[idx+len(old):];pairs.append((old,new));records.append({'anchor':k,'old_raw_sha':H(old),'new_raw_sha':H(new),'native_anchored_p_xml_exact':len(ids(o)),'old_outer_rows':len(o.findall(q('tr'))),'new_outer_rows':len(n.findall(q('tr'))),'new_grid':nr['new_grid'],'inline_no_rail_steps':nr['inline_assumptions_no_separate_rail'],'opening_bars_only':True,'connector_inventory_exact_between_prior_and_revised':True})
  back=dst
  for old,new in reversed(pairs):assert back.count(new)==1;back=back.replace(new,old,1)
  assert back==raw
  with ZipFile(a.out,'w')as w:
   w.comment=z.comment
   for i in z.infolist():w.writestr(copy.copy(i),dst if i.filename=='word/document.xml'else z.read(i.filename))
  with ZipFile(a.out)as w:assert w.testzip()is None and all(w.read(k)==z.read(k)for k in z.namelist()if k!='word/document.xml')
  rep={'base_sha':H(a.src.read_bytes()),'candidate_sha':H(a.out.read_bytes()),'exact_raw_inverse_sha':H(back),'source_document_sha':H(raw),'candidate_document_sha':H(dst),'all_other_zip_parts_exact':True,'actual_559_native_paragraphs_exact':sum(x['native_anchored_p_xml_exact']for x in records)==559,'zero_original_visible_text_or_semantic_event_differences':True,'scope_guards':records};a.out.with_suffix('.agents-rails-replay.json').write_text(json.dumps(rep,ensure_ascii=False,indent=2));print(json.dumps(rep,ensure_ascii=False))
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('src',type=Path);p.add_argument('source_sha');p.add_argument('out',type=Path);main(p.parse_args())
