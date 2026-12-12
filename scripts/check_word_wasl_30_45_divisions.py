#!/usr/bin/env python3
import argparse,json,re
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
PID=W14+'paraId'
DIG=str.maketrans('٠١٢٣٤٥٦٧٨٩۰۱۲۳۴۵۶۷۸۹','01234567890123456789')
EXPECTED={
30:{'41453424'},31:set(),32:set(),33:set(),34:set(),
35:{'5DBDC864','39D362B1','0D0BB31C','687F9C6D','6FFD1C8B','16C42FD1'},
36:{'6F40AD02','0854D765','67C3DA57'},
37:{'7A8D204D','6072ED38','2B91E2D0','7DE6EEF6','7DF53989','20715D91','32CF8FA3','13A36466','2C7B8D2A','09F95407','64116810','2E46BE1B','4FAE336A'},
38:{'2AC33196','72108CC7','18A71A1C','45E5B65E','1698E12D','67C57247','435C4925','79CB41B6'},
39:{'5406569F','75E511BE','4D19D72B'},
40:{'5DB879AE','0DD1A450','6F12CB2D'},
41:{'34517200','43B57654','666B21D0'},
42:{'60A087D4','03C69636','2E15EE9D','52486754','36783825','5CDB23E6','15161A42'},
43:{'1EE78980'},44:set(),45:{'79A37CB9','66E8D4E3'}}
def txt(x): return ''.join((n.text or '') for n in x.iter() if n.tag in (W+'t',M+'t'))
def style(p):
 x=p.find(W+'pPr/'+W+'pStyle'); return x.get(W+'val','') if x is not None else ''
def cap(t):
 x=t.find(W+'tblPr/'+W+'tblCaption'); return x.get(W+'val','') if x is not None else ''
def main():
 ap=argparse.ArgumentParser();ap.add_argument('word',type=Path);ap.add_argument('--report',type=Path,required=True);ap.add_argument('--out',type=Path,required=True);a=ap.parse_args()
 r=json.loads(a.report.read_text(encoding='utf-8'))
 with ZipFile(a.word) as z: assert z.testzip() is None; root=E.fromstring(z.read('word/document.xml'))
 body=root.find(W+'body'); kids=list(body); heads=[]
 for i,ch in enumerate(kids):
  if ch.tag!=W+'p': continue
  s=' '.join(txt(ch).split()); m=re.fullmatch(r'الوصل\s+([٠-٩0-9]+)',s)
  if m and style(ch)=='Heading3':
   n=int(m.group(1).translate(DIG))
   if 30<=n<=46: heads.append((n,i,ch.get(PID)))
 assert [n for n,_,_ in heads]==list(range(30,47)),[n for n,_,_ in heads]
 formatted={x['pid']:x for x in r['formatted']}
 all_expected=set().union(*EXPECTED.values()); actual_all=set(); rows=[]
 for (n,a0,_),(n2,b0,_) in zip(heads,heads[1:]):
  pids={p.get(PID) for ch in kids[a0:b0] for p in ch.iter(W+'p') if p.get(PID)}
  actual={pid for pid in pids if pid in formatted}
  assert actual==EXPECTED[n],(n,sorted(actual),sorted(EXPECTED[n]))
  table_count=sum(1 for ch in kids[a0:b0] for t in ch.iter(W+'tbl') if cap(t)=='ContinuationExhaustiveDivision')
  assert table_count==len(actual),(n,table_count,len(actual))
  actual_all|=actual
  rows.append({'connection':n,'divisions':len(actual),'formatted_pids':sorted(actual)})
 assert actual_all==all_expected,(sorted(actual_all),sorted(all_expected))
 assert len(all_expected)==50
 out={'status':'verified','boundary_source':'actual Word Heading3 titles','range':'word-connections-30-through-45','division_count':50,'per_connection':rows,'page_safe_max_region_rows':r.get('page_safe_max_region_rows')}
 a.out.write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(json.dumps(out,ensure_ascii=False))
if __name__=='__main__':main()
