#!/usr/bin/env python3
import argparse,json
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
from apply_paradox_originality_signal import DATA,DOC,verify
def main():
    p=argparse.ArgumentParser();p.add_argument('docx',type=Path);p.add_argument('--report',type=Path,required=True);a=p.parse_args()
    d=json.loads(DATA.read_text(encoding='utf-8'))
    with ZipFile(a.docx) as z:root=E.fromstring(z.read(DOC),E.XMLParser(remove_blank_text=False,huge_tree=True))
    r=verify(root,d);a.report.write_text(json.dumps(r,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(json.dumps(r,ensure_ascii=False))
if __name__=='__main__':main()
