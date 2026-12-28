#!/usr/bin/env python3
"""Exhaustive native layout slice visual gate. Every final body core block appears
in exactly one planned core interval. Actual slice DOCX subtrees are rendered in
LibreOffice, all resulting PDF pages rasterized and scanned for out-of-page text,
body-margin crossings and field errors. Slice pagination is intentionally local."""
import argparse,hashlib,json,os,subprocess,concurrent.futures,threading,time,re
from pathlib import Path
import fitz
from PIL import Image,ImageDraw
H=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
lock=threading.Lock()
def scan(pdf,folder,chunk):
 doc=fitz.open(pdf);report={'chunk':chunk['chunk'],'core':[chunk['core_start'],chunk['core_end_exclusive']],'render':[chunk['render_start'],chunk['render_end_exclusive']],'overlap_context_blocks':chunk['overlap_context_blocks'],'actual_running_topic_context':chunk.get('actual_running_topic_context'),'pdf_sha':H(pdf),'local_pages':len(doc),'page_inventory':[],'contact_sheets':[],'header_field_errors':[],'body_field_errors':[],'out_of_page':[],'body_margin_crossings':[]}
 iw,ih=295,421;cols,rows=4,3;ct=None;d=None;sheetn=0
 for i,page in enumerate(doc):
  w,h=page.rect.width,page.rect.height;data=page.get_text('dict',flags=fitz.TEXTFLAGS_TEXT);chars=0;outside=[];margin=[];header_err=[];body_err=[];nums=[]
  for b in data.get('blocks',[]):
   if b.get('type')!=0:continue
   for l in b['lines']:
    s=''.join(z['text']for z in l['spans']);x0,y0,x1,y1=l['bbox'];chars+=len(s.strip())
    if x0<-1 or y0<-1 or x1>w+1 or y1>h+1:outside.append([s[:100],[round(x,1)for x in l['bbox']]])
    if abs(w-595.3)<2 and abs(h-841.9)<2 and y0>=108 and y1<=h-75 and (x0<95 or x1>w-95):margin.append([s[:100],[round(x,1)for x in l['bbox']]])
    if any(e in s for e in ['Error: Reference source not found','Error! Reference source not found','Error! Bookmark not defined','Error: Bookmark not defined']):
     (header_err if y0<105 else body_err).append(s)
    if (y0<95 or y1>h-52)and re.fullmatch('[0-9٠-٩۰-۹]+',s.strip()):nums.append(s.strip())
  page_info={'local_page':i+1,'size_pt':[round(w,2),round(h,2)],'text_chars':chars,'page_number_candidates':nums,'image_count':len(page.get_images(full=True)),'header_field_errors':header_err,'body_field_errors':body_err,'text_outside_page':outside,'body_margin_crossings':margin}
  report['page_inventory'].append(page_info)
  for k,v in [('header_field_errors',header_err),('body_field_errors',body_err),('out_of_page',outside),('body_margin_crossings',margin)]:
   if v:report[k].append({'local_page':i+1,'details':v})
  pix=page.get_pixmap(matrix=fitz.Matrix(.55,.55),alpha=False,colorspace=fitz.csRGB);im=Image.frombytes('RGB',[pix.width,pix.height],pix.samples);im.thumbnail((iw-6,ih-20))
  if i%(cols*rows)==0:ct=Image.new('RGB',(cols*iw,rows*ih),'#eeeeee');d=ImageDraw.Draw(ct);sheetn+=1
  slot=i%(cols*rows);x=(slot%cols)*iw;y=(slot//cols)*ih;ct.paste(im,(x+(iw-im.width)//2,y));d.text((x+5,y+ih-18),f'C{chunk["chunk"]:02} p{i+1} | {chars}',fill='black')
  if slot==cols*rows-1 or i==len(doc)-1:
   sp=folder/f'contact-{sheetn:04}.jpg';ct.save(sp,quality=82,optimize=True);report['contact_sheets'].append(sp.name)
  # Save readable targeted pages, with reason in inventory; no isolated error conclusively treated global.
  if outside or body_err:
   p=page.get_pixmap(matrix=fitz.Matrix(1.4,1.4),alpha=False);p.save(folder/f'flagged-page-{i+1:04}.png')
 report['global_pagination_not_verified']=True
 (folder/'slice-visual-audit.json').write_text(json.dumps(report,ensure_ascii=False,indent=1));return report
def render_one(src,chunk,root,renderer,a):
 folder=root/f'chunk-{chunk["chunk"]:03}';folder.mkdir(exist_ok=True);rep=folder/'slice-visual-audit.json';prefix=folder/'native-slice';docx=prefix.with_suffix('.docx');pdf=prefix.with_suffix('.pdf');log=folder/'render.log'
 if rep.exists()and pdf.exists():
  x=json.loads(rep.read_text());assert x['pdf_sha']==H(pdf) and x['core']==[chunk['core_start'],chunk['core_end_exclusive']];return x
 print('START SLICE',chunk['chunk'],chunk['core_start'],chunk['core_end_exclusive'],flush=True)
 # Wait if current worker pool is under severe shared-memory pressure.
 try:
  import psutil
  while psutil.virtual_memory().available<1800*1024*1024:time.sleep(10)
 except ImportError:pass
 if not docx.exists():
  with open(folder/'extract.log','w')as lf:
   p=subprocess.run(['python',str(renderer/'render_excerpt.py'),str(src),str(prefix),'--start',str(chunk['render_start']),'--end',str(chunk['render_end_exclusive']),'--no-render'],stdout=lf,stderr=subprocess.STDOUT,timeout=240)
  if p.returncode!=0 or not docx.exists():raise RuntimeError(f'Extract failed {chunk["chunk"]}')
 if not pdf.exists():
  profile=folder/'lo-profile';env=dict(os.environ);env['FONTCONFIG_FILE']=str(renderer/'fonts.conf');env['XDG_CACHE_HOME']=str(renderer/'cache');env['HOME']=str(renderer)
  opt='pdf:writer_pdf_Export:{"UseTaggedPDF":{"type":"boolean","value":"false"},"ExportBookmarks":{"type":"boolean","value":"false"}}'
  with open(log,'w')as lf:
   p=subprocess.run(['soffice','-env:UserInstallation='+profile.as_uri(),'--headless','--convert-to',opt,'--outdir',str(folder),str(docx)],env=env,stdout=lf,stderr=subprocess.STDOUT,timeout=a.timeout)
  if p.returncode!=0 or not pdf.exists():raise RuntimeError(f'Writer PDF slice {chunk["chunk"]} failed: {log.read_text()[-300:]}')
 x=scan(pdf,folder,chunk)
 print('DONE SLICE',chunk['chunk'],'local pages',x['local_pages'],'outside',len(x['out_of_page']),'field body/header',len(x['body_field_errors']),len(x['header_field_errors']),flush=True)
 return x
def main(a):
 src=a.docx.resolve();root=a.output.resolve();root.mkdir(parents=True,exist_ok=True);renderer=a.renderer.resolve();plan=json.loads(a.plan.read_text());assert plan['source_sha']==H(src)and plan['all_covered_exactly_once']
 chs=plan['chunks'];results={};failures={}
 with concurrent.futures.ThreadPoolExecutor(max_workers=a.workers)as pool:
  future={pool.submit(render_one,src,ch,root,renderer,a):ch for ch in chs}
  for f in concurrent.futures.as_completed(future):
   ch=future[f]
   try:x=f.result();results[ch['chunk']]={k:v for k,v in x.items()if k!='page_inventory'}
   except Exception as ex:failures[ch['chunk']]=str(ex);print('FAILED SLICE',ch['chunk'],str(ex),flush=True)
   report={'source_sha':H(src),'planned_chunks':len(chs),'completed_chunks':len(results),'failed_chunks':failures,'completed_core_blocks':sum(x['core'][1]-x['core'][0]for x in results.values()),'planned_core_blocks':plan['body_core_blocks'],'result_by_chunk':results,'all_core_layout_covered':len(results)==len(chs)and not failures,'global_pagination_not_verified':True,'global_TOC_PAGEREF_hold':True}
   with lock:(root/'slice-visual-progress.json').write_text(json.dumps(report,ensure_ascii=False,indent=1))
 print(json.dumps({k:v for k,v in report.items()if k!='result_by_chunk'},ensure_ascii=False),flush=True)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('docx',type=Path);p.add_argument('plan',type=Path);p.add_argument('output',type=Path);p.add_argument('--renderer',type=Path,default=Path('restored-root/renderer'));p.add_argument('--workers',type=int,default=2);p.add_argument('--timeout',type=int,default=900);main(p.parse_args())
