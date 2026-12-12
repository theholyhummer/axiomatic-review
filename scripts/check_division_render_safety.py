#!/usr/bin/env python3
import argparse,json,re,subprocess,tempfile
from pathlib import Path
def main():
 ap=argparse.ArgumentParser();ap.add_argument('pdf',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
 with tempfile.NamedTemporaryFile(suffix='.txt') as f:
  subprocess.run(['pdftotext','-layout',str(a.pdf),f.name],check=True)
  text=Path(f.name).read_text(encoding='utf-8',errors='ignore')
 pages=text.split('\f')
 counts=[len(re.findall(r'[A-Za-z0-9\u0600-\u06ff]',p)) for p in pages]
 runs=[];i=50
 while i<len(counts):
  if counts[i]<=8:
   j=i+1
   while j<len(counts) and counts[j]<=8:j+=1
   if j-i>=2:runs.append({'first_pdf_page':i+1,'last_pdf_page':j,'char_counts':counts[i:j]})
   i=j
  else:i+=1
 assert not runs,runs
 out={'status':'verified','pdf_pages':len(pages),'minimum_checked_page':51,'rail_only_or_blank_runs':runs,'low_text_threshold_chars':8}
 a.report.write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(json.dumps(out,ensure_ascii=False))
if __name__=='__main__':main()
