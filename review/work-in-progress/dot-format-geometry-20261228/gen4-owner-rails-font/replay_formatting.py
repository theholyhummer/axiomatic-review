#!/usr/bin/env python3
"""Complete reproducible author-requested formatting staging; never edits input/main.
All stages are isolated. Existing stage files reused only when exact source and script hashes
match the generated journal. Source is frozen by SHA supplied by root."""
import argparse,hashlib,json,subprocess,sys,time,os
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
H=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def cover_hash(src):
 W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';A='{http://schemas.openxmlformats.org/drawingml/2006/main}';R='{http://schemas.openxmlformats.org/officeDocument/2006/relationships}'
 with ZipFile(src)as z:
  with z.open('word/document.xml')as f:
   context=E.iterparse(f,events=('end',),tag=W+'p');_,first=next(context);blip=next(first.iter(A+'blip'));rid=blip.get(R+'embed')
  rr=E.fromstring(z.read('word/_rels/document.xml.rels'));target=next(e.get('Target')for e in rr if e.get('Id')==rid);return hashlib.sha256(z.read('word/'+target)).hexdigest()
def main(a):
 base=a.workspace.resolve();src=a.source.resolve();out=a.output.resolve();ref=a.reference.resolve();cov=a.cover.resolve();font=a.font.resolve();out.mkdir(parents=True,exist_ok=True)
 assert H(src)==a.sha256 and H(cov)=='95db3a62716f59b7217ff18fcb64f1f8c670d691bd1ad243bc12280d4e25100b'
 assert H(ref)=='ab19b12287f582a4dfa45105fedbf58ed950c375e9acf50acc8e16427ed04c42' and H(font)=='eec231c282e6eaca00b795b2edba91264344ab7fa243b4691ef3b713a09b3648' and H(base/'restored-root/renderer/fonts/ReemKufi.ttf')=='33ead1986cd48c138c4d906c9e5a6341877268461f97623409a2014de1cd4aa4'
 jfile=out/'workflow-journal.json';report={'frozen_content':str(src),'source_sha':H(src),'reference_sha':H(ref),'cover_sha':H(cov),'font_sha':H(font),'stages':[]}
 if jfile.exists():
  old=json.loads(jfile.read_text());assert all(old[k]==report[k]for k in ('source_sha','reference_sha','cover_sha','font_sha'));report=old
 def save():jfile.write_text(json.dumps(report,ensure_ascii=False,indent=2))
 last=src
 stages=[
 ('01-cover','cover-work/apply_cover.py',[cov]),
 ('02-reference-style','format-work/apply_style.py',[ref]),
 ('03-table-geometry','geometry-work/transform_geometry.py',[ref]),
 ('04-running-header-geometry','geometry-work/transform_headers.py',[]),
 ('05-native-connector-arrows','geometry-work/connector_arrows.py',[]),
 ('06-fitch-widths','geometry-work/normalize_fitch_widths.py',[]),
 ('07-native-figures','geometry-work/add_semantic_diagrams.py',[]),
 ('07b-contents-tabs','final-format-work/fit_contents_tabs.py',[]),
 ('08-chapter-openers','chapter-work/build_openers.py',[]),
 ('09-reference-fonts','chapter-work/font_transfer.py',[ref]),
 ('10-title-font','chapter-work/embed_thuluth.py',[font]),
 ('11-small-figures','final-format-work/fit_small_figure_cells.py',[]),
 ('12-reem-kufi','final-format-work/embed_reem_kufi.py',[base/'restored-root/renderer/fonts/ReemKufi.ttf']),
 ('13-boxless-tree-figures','final-format-work/unbox_tree_figures.py',[])]
 for name,script,extras in stages:
  target=out/(name+'.docx');sc=base/script;log=out/(name+'.log');inp=H(last);sch=H(sc)
  if target.exists():
   rec=next((r for r in report['stages']if r['name']==name),None)
   assert rec and rec['input_sha']==inp and rec['script_sha']==sch and H(target)==rec['output_sha'],(name,'stage exists without exact recorded provenance')
   last=target;continue
  start=time.time();print('START',name,inp,flush=True)
  if name=='01-cover' and cover_hash(last)==H(cov):
   import shutil;shutil.copyfile(last,target);log.write_text('Cover already exact; no package changes.\n')
  else:
   cmd=[sys.executable,str(sc),str(last),*[str(x)for x in extras],str(target)]
   if name=='02-reference-style':cmd=[sys.executable,str(sc),str(last),str(target),str(ref)]
   # embed_thuluth positional order is SOURCE FONT OUTPUT; all other stages same.
   with open(log,'w')as lf:res=subprocess.run(cmd,cwd=base,stdout=lf,stderr=subprocess.STDOUT)
   if res.returncode!=0:
    print('FAILED',name,'see',log,flush=True);raise RuntimeError(log.read_text()[-5000:])
  assert target.exists();report['stages'].append({'name':name,'input_sha':inp,'script_sha':sch,'output_sha':H(target),'path':str(target),'duration_s':round(time.time()-start,2),'log':str(log)});save();last=target;print('DONE',name,H(last),flush=True)
 print('START independent structural audit',flush=True)
 audit=out/'structural-audit.json';log=out/'structural-audit.log'
 with open(log,'w')as lf:res=subprocess.run([sys.executable,str(base/'final-format-work/structural_audit_streaming.py'),str(out/'01-cover.docx'),str(last),str(ref),str(audit)],stdout=lf,stderr=subprocess.STDOUT,cwd=base)
 report['structural_audit']={'returncode':res.returncode,'report':str(audit),'log':str(log)};report['final_sha']=H(last);report['final_path']=str(last);save()
 print(log.read_text()[-6000:],flush=True)
 if res.returncode:raise RuntimeError('Independent structural audit held')
 # Owner-required independent full linear text equivalent of CTRL+A for all original content.
 linear=out/'linear-text-audit.json';llog=out/'linear-text-audit.log'
 print('START independent full original linear text comparison',flush=True)
 with open(llog,'w')as lf:lr=subprocess.run([sys.executable,str(base/'final-format-work/linear_text_audit.py'),str(src),str(last),str(jfile),str(linear)],stdout=lf,stderr=subprocess.STDOUT,cwd=base)
 report['linear_text_audit']={'returncode':lr.returncode,'report':str(linear),'log':str(llog)};save()
 print(llog.read_text()[-5000:],flush=True)
 if lr.returncode:raise RuntimeError('Independent original linear text audit held')
 # Mandatory owner proof-font/footnote override audit after EVERY formatting stage.
 typography=out/'proof-typography-audit.json';tlog=out/'proof-typography-audit.log'
 print('START independent full proof typography and note-size audit',flush=True)
 with open(tlog,'w')as lf:tr=subprocess.run([sys.executable,str(base/'final-format-work/audit_proof_typography.py'),str(last),str(typography)],stdout=lf,stderr=subprocess.STDOUT,cwd=base)
 report['proof_typography_audit']={'returncode':tr.returncode,'report':str(typography),'log':str(tlog)};save()
 print(tlog.read_text()[-5000:],flush=True)
 if tr.returncode:raise RuntimeError('Independent owner proof typography gate held')
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('sha256');p.add_argument('output',type=Path);p.add_argument('--workspace',type=Path,default=Path.cwd());p.add_argument('--reference',type=Path,default=Path('owner-design-reference-20261228/الوصل-والفصل-تحرير.docx'));p.add_argument('--cover',type=Path,default=Path('owner-design-reference-20261228/1798493796449.jpg'));p.add_argument('--font',type=Path,default=Path('restored-root/renderer/fonts/Khatt-Thuluthy-Samt.ttf'));main(p.parse_args())
