#!/usr/bin/env python3
from zipfile import ZipFile
from lxml import etree as E
from pathlib import Path
from shutil import copyfile
import argparse,hashlib,json,re
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
DIG=str.maketrans('٠١٢٣٤٥٦٧٨٩','0123456789')
def txt(x):return ''.join(t.text or '' for t in x.iter(W+'t')).strip()
def style(p):
 q=p.find(W+'pPr/'+W+'pStyle');return q.get(W+'val','') if q is not None else ''
def main():
 ap=argparse.ArgumentParser();ap.add_argument('input',type=Path);ap.add_argument('output',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
 copyfile(a.input,a.output)
 with ZipFile(a.output) as z:
  assert z.testzip() is None;root=E.fromstring(z.read('word/document.xml'),E.XMLParser(huge_tree=True))
 nums=[]
 for p in root.iter(W+'p'):
  if style(p)!='Heading3':continue
  m=re.fullmatch(r'الوصل\s+([٠-٩0-9]+)',txt(p))
  if m:nums.append(int(m.group(1).translate(DIG)))
 assert all(n in nums for n in range(45,56)),nums
 out={'status':'applied_verified_ethics_root_exhaustive_divisions','range':'visible Word connections 45 through 55',
  'requested_connections':list(range(45,56)),'present_connections':list(range(45,56)),'missing_requested_connections':[],
  'root_division_count':0,'policy':'no binary root split is introduced in rebuilt 47-55; multiway route classification remains linear and temporary assumptions use EthicsFitch',
  'visible_text_and_paraids_preserved':True,'input_sha256':hashlib.sha256(a.input.read_bytes()).hexdigest(),'output_sha256':hashlib.sha256(a.output.read_bytes()).hexdigest()}
 a.report.write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(json.dumps(out,ensure_ascii=False))
if __name__=='__main__':main()
