#!/usr/bin/env python3
"""Render all actual detected text margin crossings as readable line+context clips;
for manual review, not a substitute for all-page raster inventory."""
import argparse,json,re
from pathlib import Path
import fitz
from PIL import Image,ImageDraw
def main(a):
 rows=[];root=a.directory.resolve();out=root/'margin-review';out.mkdir(exist_ok=True)
 for folder in sorted(root.glob('chunk-*')):
  p=folder/'slice-visual-audit.json'
  if not p.exists():continue
  j=json.loads(p.read_text());pdf=folder/'native-slice.pdf';doc=fitz.open(pdf)
  for flag in j['body_margin_crossings']:
   pg=doc[flag['local_page']-1]
   for n,(s,b) in enumerate(flag['details']):
    rect=fitz.Rect(0,max(0,b[1]-14),pg.rect.width,min(pg.rect.height,b[3]+14))
    pix=pg.get_pixmap(matrix=fitz.Matrix(1.55,1.55),clip=rect,alpha=False)
    im=Image.frombytes('RGB',[pix.width,pix.height],pix.samples)
    rows.append((f'chunk {j["chunk"]} local page {flag["local_page"]} flag {n+1}, x={b[0]}..{b[2]}pt',im,j['chunk'],flag['local_page'],n+1,b,s))
 for i in range(0,len(rows),10):
  chunk=rows[i:i+10];w=max(x[1].width for x in chunk);h=sum(x[1].height+20 for x in chunk);img=Image.new('RGB',(w,h),'#eeeeee');d=ImageDraw.Draw(img);y=0
  for label,im,*_ in chunk:d.text((4,y),label,fill='black');y+=20;img.paste(im,(0,y));y+=im.height
  img.save(out/f'flags-{i//10+1:03}.png')
 (out/'flags-inventory.json').write_text(json.dumps([{'chunk':r[2],'page':r[3],'flag':r[4],'bbox':r[5],'text':r[6]}for r in rows],ensure_ascii=False,indent=1));print('flagged visual lines',len(rows),'sheets',(len(rows)+9)//10)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('directory',type=Path);main(p.parse_args())
