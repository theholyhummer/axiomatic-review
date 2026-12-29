#!/usr/bin/env python3
"""Guarded generation publication of the ONE authoritative formatted working DOCX.
Requires exact frozen source SHA, deterministic complete replay journal, independent
whole-native semantic+rail/ID audit, and parent-approved descendant lineage for
every update. Canonical is replaced atomically only after verifying current generation;
prior bytes and manifest retained in backups. Never edits manuscript content."""
import argparse,datetime,fcntl,hashlib,json,os,shutil,tempfile
from pathlib import Path
ROOT=Path('/workspace/shared/axiomatic-current')
NAME='الوصل والفصل.docx'
H=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def jsonload(p):return json.loads(Path(p).read_text())
def fsyncdir(p):
 fd=os.open(str(p),os.O_RDONLY|os.O_DIRECTORY)
 try:os.fsync(fd)
 finally:os.close(fd)
def atomic_write(p,raw):
 p=Path(p);fd,tmp=tempfile.mkstemp(prefix='.'+p.name+'.',suffix='.tmp',dir=p.parent)
 try:
  with os.fdopen(fd,'wb')as w:w.write(raw);w.flush();os.fsync(w.fileno())
  os.replace(tmp,p);fsyncdir(p.parent)
 finally:
  if os.path.exists(tmp):os.unlink(tmp)
def atomic_copy(src,dst,expected):
 src,dst=Path(src),Path(dst);fd,tmp=tempfile.mkstemp(prefix='.'+dst.name+'.',suffix='.tmp',dir=dst.parent)
 try:
  with open(src,'rb')as r,os.fdopen(fd,'wb')as w:shutil.copyfileobj(r,w,1024*1024);w.flush();os.fsync(w.fileno())
  assert H(tmp)==expected
  os.replace(tmp,dst);fsyncdir(dst.parent);assert H(dst)==expected
 finally:
  if os.path.exists(tmp):os.unlink(tmp)
def payload(j):return json.dumps(j,ensure_ascii=False,indent=2).encode('utf-8')
def main(a):
 source=a.source.resolve();candidate=a.candidate.resolve();journal=a.journal.resolve();auditfile=a.audit.resolve()
 source_sha=H(source);format_sha=H(candidate);j=jsonload(journal);audit=jsonload(auditfile)
 assert j['source_sha']==source_sha and j['final_sha']==format_sha
 assert Path(j['final_path']).resolve()==candidate
 assert audit['structural_gate_pass'] is True and not audit['errors'] and audit['final_sha']==format_sha
 stages=j['stages'];assert stages[0]['input_sha']==source_sha and stages[-1]['output_sha']==format_sha
 assert all(x['output_sha']==y['input_sha']for x,y in zip(stages,stages[1:]))
 assert audit['source_sha']==stages[0]['output_sha']  # Exact post-authorized-cover source baseline.
 assert stages[0]['name']=='01-cover' and stages[-1]['name']=='13-boxless-tree-figures'
 assert j['structural_audit']['returncode']==0
 # Mandatory independent owner-requested full original linear text gate.
 assert j.get('linear_text_audit',{}).get('returncode')==0
 lp=Path(j['linear_text_audit']['report']);linear=jsonload(lp)
 assert linear['source_docx_sha']==source_sha and linear['formatted_docx_sha']==format_sha and linear['entire_original_text_exact'] is True
 assert linear['all_comparable_original_different_characters']==0 and linear['all_comparable_original_different_paragraphs']==0
 assert linear['body']['source_comparable']==linear['body']['formatted_comparable_original']
 extra={}
 if j.get('proof_typography_audit'):
  tp=j['proof_typography_audit'];assert tp['returncode']==0;tf=Path(tp['report']);ta=jsonload(tf)
  assert ta['source_docx_sha']==format_sha and ta['proof_typography_pass'] is True and not ta['errors'] and not ta['direct_non_note_rendered_11_5pt_runs'] and not ta['note_errors']
  extra['independent_proof_typography_gate']={'pass':True,'report':str(tf.resolve()),'sha256':H(tf),'counts':ta['counts'],'no_rendered_11_5pt_outside_notes':True,'styles':ta['styles']}
 elif a.expected_generation is not None and a.expected_generation>=3:raise RuntimeError('Missing mandatory newest owner proof typography gate')
 if a.heading_audit:
  ha=jsonload(a.heading_audit);assert ha['source_sha']==source_sha and ha['formatted_sha']==format_sha and ha['pass'] is True and ha['all_212_labels_exact_text_normal_outline9'] and ha['targeted_H3_count']==0 and ha['exact_proof_explanation_H3']==60
  extra['independent_owner_internal_heading_gate']={'pass':True,'report':str(a.heading_audit.resolve()),'sha256':H(a.heading_audit),'demoted_labels':212,'proof_explanation_H3':60}
 elif a.expected_generation is not None and a.expected_generation==3:raise RuntimeError('Missing independent exact owner Heading3 gate')
 if a.connector_audit:
  c=jsonload(a.connector_audit);assert c['changed_sha']==format_sha and c['all_native_connector_paths_verified'] is True and c['all_blank_cells_paragraphs_preserved'] is True and c['no_duplicate_connector_docPr_ids'] is True
  assert c['tables']==c['split']+c['return'] and c['native_shapes']==2*c['split']+4*c['return']
  extra['independent_native_connector_gate']={'pass':True,'report':str(a.connector_audit.resolve()),'sha256':H(a.connector_audit),'tables':c['tables'],'split':c['split'],'return':c['return'],'native_shapes':c['native_shapes']}
 if a.changed_visual:
  v=jsonload(a.changed_visual);assert v['final_word_sha']==format_sha
  if v.get('actual_changed_scope_visual_pass') is True:
   assert v['scope_anchor_set']==['253B8ACC','34CDEDFD','33F7ECEB','2078A395','65F7B9EF'] and v['opener_roman_set']==['I','II','III','IV','V','VI'] and v['all_actual_pages_inspected'] is True and v['no_body_clipping_or_overlapping'] is True
   assert all(H(Path(x['path']))==x['sha256'] for x in v['actual_visual_pages'])
   extra['changed_scope_visual_gate']={'pass':True,'report':str(a.changed_visual.resolve()),'sha256':H(a.changed_visual),'actual_pages':len(v['actual_visual_pages']),'actual_scope_anchors':v['scope_anchor_set'],'opener_roman_set':v['opener_roman_set']}
  else:
   assert all(x['pixel_differences']==0 and x['pilot_png_sha']==x['final_png_sha']for x in v['actual_rendered_owner_split_merge_pages'])
   extra['changed_scope_visual_gate']={'pass':True,'report':str(a.changed_visual.resolve()),'sha256':H(a.changed_visual),'owner_source_anchor':v['source_anchor'],'exact_pilot_final_pixels':True}
 ROOT.mkdir(parents=True,exist_ok=True);(ROOT/'backups').mkdir(exist_ok=True)
 canonical=ROOT/NAME;mf=ROOT/'manifest.json';pending=ROOT/'.pending-publication.json';lock=ROOT/'.publish.lock'
 with open(lock,'a+b')as lf:
  fcntl.flock(lf.fileno(),fcntl.LOCK_EX)
  if pending.exists():
   # Crash recovery: only finish the manifest if already-replaced canonical bytes
   # exactly match previously authorized pending candidate; otherwise retain old generation.
   pen=jsonload(pending);actual=H(canonical)if canonical.exists()else None
   if actual==pen['new_manifest']['formatted_sha256']:
    atomic_write(mf,payload(pen['new_manifest']));pending.unlink();fsyncdir(ROOT)
   elif actual==pen.get('old_format_sha'):
    pending.unlink();fsyncdir(ROOT)
   else:raise RuntimeError('Canonical recovery mismatch; manual investigation required, no overwrite')
  prior=jsonload(mf)if mf.exists()else None
  if a.init:
   assert prior is None and not canonical.exists(),'Canonical already exists; use guarded descendant update'
   generation=1;lineage={'type':'initial independent structural pass','source_sha256':source_sha};backup=None
  else:
   assert prior and canonical.exists()and H(canonical)==prior['formatted_sha256'],'Canonical/manifest mismatch'
   assert a.expected_generation==prior['generation'] and a.expected_parent_source==prior['semantic_source_sha256'],'Stale publisher generation'
   assert a.lineage is not None,'Verified descendant merge evidence required'
   lineage=jsonload(a.lineage)
   assert lineage.get('verified') is True and lineage.get('parent_source_sha256')==prior['semantic_source_sha256'] and lineage.get('descendant_source_sha256')==source_sha and lineage.get('merge_evidence'),'No explicit current-parent descendant approval'
   assert source_sha!=prior['semantic_source_sha256'],'Refuse obsolete or duplicate semantic source'
   generation=prior['generation']+1
   backup=ROOT/'backups'/f'g{prior["generation"]:04}-{prior["formatted_sha256"][:16]}.docx'
   bm=backup.with_suffix('.manifest.json')
   if backup.exists():assert H(backup)==prior['formatted_sha256']
   else:atomic_copy(canonical,backup,prior['formatted_sha256'])
   atomic_write(bm,payload(prior))
  manifest={'schema_version':1,'generation':generation,'canonical_file':str(canonical),'semantic_source_sha256':source_sha,'formatted_sha256':format_sha,'byte_count':candidate.stat().st_size,'source_input':str(source),'formatted_build_input':str(candidate),'status':'authoritative formatted working file; not final publication','source_freshness':'behind_known_pending_merges' if a.pending_source_prefix else 'latest_verified_merged_generation_at_publication','known_pending_semantic_source_prefix':a.pending_source_prefix,'pending_global_pagination_and_official_indexes':True,'visual_release_gate':'still pending complete latest global visual and final scientific investigation','independent_structural_gate':{'pass':True,'report':str(auditfile),'sha256':H(auditfile),'source_post_cover_sha256':audit['source_sha'],'original_global_paraIDs':audit.get('original_global_paraIDs'),'formatted_global_paraIDs':audit.get('final_global_paraIDs'),'footnotes':audit.get('footnotes')},'workflow_journal':{'path':str(journal),'sha256':H(journal)},'independent_linear_text_gate':{'pass':True,'report':str(lp),'sha256':H(lp),'source_comparable_body':linear['body']['source_comparable'],'different_characters':0,'different_paragraphs':0,'authorized_added_blocks':len(linear['authorized_additions'])},'lineage':lineage,'previous_generation_backup':str(backup)if backup else None,'published_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
  manifest.update(extra)
  atomic_write(pending,payload({'old_format_sha':prior['formatted_sha256']if prior else None,'new_manifest':manifest}))
  atomic_copy(candidate,canonical,format_sha)
  atomic_write(mf,payload(manifest));pending.unlink();fsyncdir(ROOT)
  assert H(canonical)==manifest['formatted_sha256'] and jsonload(mf)==manifest
  print(json.dumps(manifest,ensure_ascii=False,indent=2))
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('candidate',type=Path);p.add_argument('journal',type=Path);p.add_argument('audit',type=Path);p.add_argument('--init',action='store_true');p.add_argument('--expected-generation',type=int);p.add_argument('--expected-parent-source');p.add_argument('--lineage',type=Path);p.add_argument('--pending-source-prefix');p.add_argument('--connector-audit',type=Path);p.add_argument('--changed-visual',type=Path);p.add_argument('--heading-audit',type=Path);main(p.parse_args())
