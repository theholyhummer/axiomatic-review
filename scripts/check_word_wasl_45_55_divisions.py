#!/usr/bin/env python3
from zipfile import ZipFile
from lxml import etree as E
from pathlib import Path
import argparse,json,re,hashlib

W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
DIG=str.maketrans('٠١٢٣٤٥٦٧٨٩','0123456789')

def txt(x):return ''.join(t.text or '' for t in x.iter(W+'t')).strip()
def style(p):
 q=p.find(W+'pPr/'+W+'pStyle');return q.get(W+'val','') if q is not None else ''
def cap(t):
 q=t.find(W+'tblPr/'+W+'tblCaption');return q.get(W+'val','') if q is not None else ''

def main():
 ap=argparse.ArgumentParser()
 ap.add_argument('word',type=Path)
 ap.add_argument('--apply-report',type=Path,required=True)
 ap.add_argument('--out',type=Path,required=True)
 ap.add_argument('--require-signal',action='store_true')
 a=ap.parse_args()
 ar=json.loads(a.apply_report.read_text(encoding='utf-8'))
 assert ar['status']=='applied_verified_ethics_root_exhaustive_divisions'
 assert ar['missing_requested_connections']==[]
 with ZipFile(a.word) as z:
  assert z.testzip() is None
  root=E.fromstring(z.read('word/document.xml'),E.XMLParser(huge_tree=True))
 nums=[]
 for p in root.iter(W+'p'):
  if style(p)!='Heading3':continue
  m=re.fullmatch(r'الوصل\s+([٠-٩0-9]+)',txt(p))
  if m:nums.append(int(m.group(1).translate(DIG)))
 available=[n for n in nums if 45<=n<=55]
 assert available==list(range(45,56)),available
 assert not any(cap(t)=='EthicsRootExhaustiveDivision' for t in root.iter(W+'tbl'))
 sig_div=sum(1 for t in root.iter(W+'tbl') if cap(t)=='EthicsSignalExhaustiveDivision')
 sig_conn=sum(1 for t in root.iter(W+'tbl') if cap(t)=='EthicsSignalDivisionConnector')
 assert (sig_div,sig_conn)==(ar.get('standalone_signal_divisions',0),ar.get('standalone_signal_connectors',0)),(sig_div,sig_conn,ar)
 if a.require_signal:assert (sig_div,sig_conn)==(1,2),(sig_div,sig_conn)
 out={
  'status':'verified_word_connections_45_through_55',
  'boundary_source':'actual Word Heading3 connection titles',
  'requested_connections':list(range(45,56)),
  'available_word_connections':available,
  'missing_requested_connections':[],
  'new_ethics_root_divisions':0,
  'standalone_signal_divisions':sig_div,
  'standalone_signal_connectors':sig_conn,
  'policy':'connection roots remain unsplit; strict mode requires the standalone ethics signal division and its two connectors',
  'word_sha256':hashlib.sha256(a.word.read_bytes()).hexdigest(),
 }
 a.out.write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
 print(json.dumps(out,ensure_ascii=False))

if __name__=='__main__':main()
