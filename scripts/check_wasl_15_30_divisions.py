#!/usr/bin/env python3
import argparse,json,re
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
PID=W14+'paraId'
DIG=str.maketrans('٠١٢٣٤٥٦٧٨٩','0123456789')
LABELS=['15','16','17','18','19','20','21','21.5','22','23','24','25','26','27','27.5','28','29','30']
CANONICAL={str(k):v for k,v in {"15":23,"16":24,"17":25,"18":26,"19":27,"20":28,"21":29,"22":31,"23":32,"24":33,"25":34,"26":35,"27":36,"28":38,"29":39,"30":40,"21.5":30,"27.5":37}.items()}
def txt(x):return ''.join(t.text or '' for t in x.iter(W+'t')).strip()
def style(p):
 q=p.find(W+'pPr/'+W+'pStyle');return q.get(W+'val','') if q is not None else ''
def cap(t):
 x=t.find(W+'tblPr/'+W+'tblCaption');return x.get(W+'val','') if x is not None else ''
def heading_bounds(root):
 body=root.find(W+'body');kids=list(body);heads={}
 for i,ch in enumerate(kids):
  for p in ch.iter(W+'p'):
   if style(p)!='Heading3':continue
   m=re.fullmatch(r'الوصل\s+([٠-٩0-9]+)',txt(p))
   if not m:continue
   n=int(m.group(1).translate(DIG))
   if 23<=n<=41 and n not in heads:heads[n]=i
 missing=[n for n in range(23,42) if n not in heads]
 assert not missing,('missing canonical boundaries',missing)
 return kids,heads
def main():
 ap=argparse.ArgumentParser();ap.add_argument('word',type=Path);ap.add_argument('--report',type=Path,required=True);ap.add_argument('--out',type=Path,required=True);ap.add_argument('--repo',type=Path,default=Path('.'));a=ap.parse_args()
 report=json.loads(a.report.read_text(encoding='utf-8'))
 with ZipFile(a.word) as z:assert z.testzip() is None;root=E.fromstring(z.read('word/document.xml'))
 kids,heads=heading_bounds(root)
 formatted={x['pid']:x for x in report['formatted']};skipped={x['pid']:x for x in report['skipped']};nested={x['pid']:x for x in report.get('nested_linear',[])}
 rows=[]
 for label in LABELS:
  n=CANONICAL[label];region=kids[heads[n]:heads[n+1]]
  pids={p.get(PID) for ch in region for p in ch.iter(W+'p') if p.get(PID)}
  actual=sum(1 for ch in region for t in ch.iter(W+'tbl') if cap(t)=='ContinuationExhaustiveDivision')
  expected=sum(pid in pids for pid in formatted)
  assert actual==expected,(label,n,actual,expected)
  reasons={}
  for pid in pids:
   if pid in skipped:reasons[skipped[pid]['reason']]=reasons.get(skipped[pid]['reason'],0)+1
   if pid in nested:reasons['nested_inside_half_page_branch_kept_linear']=reasons.get('nested_inside_half_page_branch_kept_linear',0)+1
  rows.append({'legacy_connection':label,'canonical_connection':n,'divisions':actual,'linear_candidates_by_reason':reasons})
 out={'status':'verified','range':'canonical-connections-23-through-40-formerly-legacy-15-through-30','legacy_connections':LABELS,'canonical_connections':[CANONICAL[x] for x in LABELS],'division_count':sum(x['divisions'] for x in rows),'per_connection':rows,'page_safe_max_region_rows':report.get('page_safe_max_region_rows')}
 assert out['division_count']>0
 a.out.write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(json.dumps(out,ensure_ascii=False))
if __name__=='__main__':main()
