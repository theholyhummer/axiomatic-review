#!/usr/bin/env python3
import argparse,json,re,subprocess,tempfile
from pathlib import Path
from PIL import Image

def groups(indices):
 out=[]
 for x in indices:
  if not out or x>out[-1][-1]+1:out.append([x])
  else:out[-1].append(x)
 return out

def line_geometry(pdf,page,tmp):
 stem=tmp/('p-'+str(page))
 subprocess.run(['pdftoppm','-f',str(page),'-l',str(page),'-singlefile','-gray','-r','45','-png',str(pdf),str(stem)],check=True,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
 im=Image.open(str(stem)+'.png').convert('L');w,h=im.size;px=im.load()
 # Ignore the page-number/header band. Detect long ruled geometry in the body.
 y0=max(0,int(h*0.08));y1=min(h,int(h*0.96));x0=max(0,int(w*0.04));x1=min(w,int(w*0.96))
 hs=[]
 for y in range(y0,y1):
  dark=sum(px[x,y]<155 for x in range(x0,x1))
  if dark>=int((x1-x0)*0.58):hs.append(y)
 vs=[]
 for x in range(x0,x1):
  dark=sum(px[x,y]<155 for y in range(y0,y1))
  if dark>=int((y1-y0)*0.42):vs.append(x)
 hg=groups(hs);vg=groups(vs)
 return {'horizontal_long_lines':len(hg),'vertical_long_lines':len(vg),'width':w,'height':h}

def main():
 ap=argparse.ArgumentParser();ap.add_argument('pdf',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
 with tempfile.TemporaryDirectory() as td:
  td=Path(td);txt=td/'book.txt'
  subprocess.run(['pdftotext','-layout',str(a.pdf),str(txt)],check=True)
  pages=txt.read_text(encoding='utf-8',errors='ignore').split('\f')
  if pages and not pages[-1].strip():pages.pop()
  counts=[len(re.findall(r'[A-Za-z0-9\u0600-\u06ff]',p)) for p in pages]
  candidates=[i+1 for i,n in enumerate(counts) if i>=50 and n<=650]
  bad=[];scanned=[]
  for page in candidates:
   g=line_geometry(a.pdf,page,td);scanned.append({'page':page,'text_chars':counts[page-1],**g})
   # The malformed case has many full-width horizontal rails plus multiple
   # long vertical rails. Ordinary headers, page rules and sparse tables do not.
   if (g['horizontal_long_lines']>=5 and g['vertical_long_lines']>=2) or g['horizontal_long_lines']>=9:
    bad.append(scanned[-1])
  assert not bad,bad
  out={'status':'verified','pdf_pages':len(pages),'candidate_pages_scanned':len(candidates),'rail_grid_pages':bad,'text_candidate_threshold':650,'horizontal_fail_threshold':5,'vertical_fail_threshold':2}
  a.report.write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(json.dumps(out,ensure_ascii=False))
if __name__=='__main__':main()
