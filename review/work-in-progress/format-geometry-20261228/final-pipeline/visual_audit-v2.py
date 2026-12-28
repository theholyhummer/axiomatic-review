#!/usr/bin/env python3
"""Render the *entire* staged Word, then pagewise visual inventory and contact sheets.
Uses the recovered exact renderer/font config. Full PDF, all pages rasterized @ 45 dpi,
12-page contact sheets, automatic block bounds and reference errors for prioritization.
Contact images are inspection aids; not a claim of human visual approval."""
import argparse,os,subprocess,time,hashlib,json,math,re
from pathlib import Path
import fitz
from PIL import Image,ImageDraw
def main(a):
 src=a.docx.resolve();out=a.output.resolve();out.mkdir(parents=True,exist_ok=True)
 here=a.renderer.resolve();profile=out/'full-lo-profile';profile.mkdir(exist_ok=True)
 env=dict(os.environ);env['FONTCONFIG_FILE']=str(here/'fonts.conf');env['XDG_CACHE_HOME']=str(here/'cache');env['HOME']=str(here)
 dest=out/(src.stem+'.pdf')
 if not dest.exists():
  print('FULL DOCX RENDER START',src,flush=True)
  with open(out/'full-render.log','w') as log:
   res=subprocess.run(['soffice','-env:UserInstallation='+profile.as_uri(),'--headless','--convert-to','pdf','--outdir',str(out),str(src)],env=env,stdout=log,stderr=subprocess.STDOUT,timeout=a.timeout)
  assert res.returncode==0 and dest.exists(),(res.returncode,'no full PDF')
 print('FULL PDF',dest,dest.stat().st_size,flush=True)
 doc=fitz.open(dest);print('PAGES',len(doc),flush=True)
 report={'source_sha':hashlib.sha256(src.read_bytes()).hexdigest(),'pdf_sha':hashlib.sha256(dest.read_bytes()).hexdigest(),'pages':len(doc),'page_inventory':[],'issues':[],'contact_sheets':[]}
 iw,ih=295,421;cols=4;rows=3;ct=None;d=None;sheetn=0
 for i,page in enumerate(doc):
  w,h=page.rect.width,page.rect.height;data=page.get_text('dict',flags=fitz.TEXTFLAGS_TEXT)
  blocks=[];outside=[];body_horizontal=[];textall=[];headers=[];footers=[];textcnt=0;page_numbers=[]
  for b in data.get('blocks',[]):
   if b.get('type')!=0:continue
   for l in b['lines']:
    s=''.join(z['text'] for z in l['spans']);x0,y0,x1,y1=l['bbox'];textall.append(s);textcnt+=len(s.strip())
    if y0<105:headers.append(s)
    if y1>h-52:footers.append(s)
    if (y0<95 or y1>h-52) and re.fullmatch(r'[0-9٠-٩۰-۹]+',s.strip()):page_numbers.append(s.strip().translate(str.maketrans('٠١٢٣٤٥٦٧٨٩۰۱۲۳۴۵۶۷۸۹','01234567890123456789')))
    # Reference A4 body text rectangle 108..496.3pt; report marginal text for manual review.
    if abs(w-595.3)<2 and abs(h-841.9)<2 and y0>=108 and y1<=h-75 and (x0<104 or x1>w-95):
     body_horizontal.append([s[:100],[round(x,1)for x in l['bbox']]])
    if x0<-1 or y0<-1 or x1>w+1 or y1>h+1:outside.append([s[:100],[round(x,1)for x in l['bbox']]])
  errtext=[s for s in textall if 'Error: Reference source not found' in s or 'Error! Reference source not found' in s or 'Error! Bookmark not defined' in s]
  entries={'page':i+1,'size_pt':[round(w,2),round(h,2)],'text_characters':textcnt,'outside_page_text':outside,'reference_errors':errtext,'body_margin_crossings':body_horizontal,'page_number_candidates':page_numbers,'header_excerpt':headers[:3],'footer_excerpt':footers[-3:],'image_count':len(page.get_images(full=True))}
  # A cover/blank chapter page can intentionally have no text; image raster screen shows it.
  if outside or errtext or body_horizontal:report['issues'].append({'page':i+1,'text_outside':outside,'reference_errors':errtext,'body_margin_crossings':body_horizontal})
  if textcnt<20 and i>0 and entries['image_count']==0:entries['possible_blank']=True
  # Low-resolution page raster for every page; contact sheets enable actual visual inspection.
  pix=page.get_pixmap(matrix=fitz.Matrix(.55,.55),alpha=False,colorspace=fitz.csRGB)
  im=Image.frombytes('RGB',[pix.width,pix.height],pix.samples);im.thumbnail((iw-6,ih-20))
  if i%(cols*rows)==0:ct=Image.new('RGB',(cols*iw,rows*ih),'#eeeeee');d=ImageDraw.Draw(ct);sheetn+=1
  slot=i%(cols*rows);x=(slot%cols)*iw;y=(slot//cols)*ih;ct.paste(im,(x+(iw-im.width)//2,y));d.text((x+5,y+ih-18),f'Page {i+1} | chars {textcnt}',fill='black')
  report['page_inventory'].append(entries)
  if slot==cols*rows-1 or i==len(doc)-1:
   sp=out/f'contact-{sheetn:04}.jpg';ct.save(sp,quality=82,optimize=True);report['contact_sheets'].append(sp.name)
  if (i+1)%100==0:print('Rasterized',i+1,'/',len(doc),flush=True)
 report['possible_blank_pages']=[p['page']for p in report['page_inventory']if p.get('possible_blank')]
 report['page_dimensions']=dict(__import__('collections').Counter(str(p['size_pt'])for p in report['page_inventory']))
 report['page_number_candidates_count']=sum(bool(p['page_number_candidates'])for p in report['page_inventory'])
 report['manual_review_remaining']=True;(out/'full-visual-inventory.json').write_text(json.dumps(report,ensure_ascii=False,indent=1))
 print(json.dumps({k:v for k,v in report.items()if k not in ['page_inventory','contact_sheets','issues']},ensure_ascii=False),flush=True)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('docx',type=Path);p.add_argument('output',type=Path);p.add_argument('--renderer',type=Path,default=Path('restored-root/renderer'));p.add_argument('--timeout',type=int,default=3600);main(p.parse_args())
