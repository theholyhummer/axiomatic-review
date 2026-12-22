#!/usr/bin/env python3
from __future__ import annotations
import argparse,hashlib,json
from copy import copy
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E

ROOT=Path(__file__).resolve().parents[1]
MANIFEST=ROOT/'review/material-foundation-repair.json'
DOC='word/document.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'

def ptext(p):
    return ''.join(t.text or '' for t in p.iter(W+'t'))

def replace_text(p,new):
    texts=list(p.iter(W+'t'))
    assert texts,'paragraph has no text nodes'
    texts[0].text=new
    for t in texts[1:]:
        t.text=''

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('src',type=Path)
    ap.add_argument('dst',type=Path)
    ap.add_argument('--report',type=Path,required=True)
    a=ap.parse_args()
    spec=json.loads(MANIFEST.read_text(encoding='utf-8'))
    with ZipFile(a.src) as zin:
        xml=zin.read(DOC)
        root=E.fromstring(xml,E.XMLParser(remove_blank_text=False,huge_tree=True))
        by_pid={p.get(W14+'paraId'):p for p in root.iter(W+'p') if p.get(W14+'paraId')}
        records=[]
        for row in spec['replacements']:
            pid=row['para_id']
            assert pid in by_pid,(pid,'missing paraId')
            p=by_pid[pid]
            old=ptext(p)
            if old.strip()==row['new'].strip():
                if old!=row['new']:
                    replace_text(p,row['new'])
                    status='normalized_repaired'
                else:
                    status='already_repaired'
            else:
                accepted_previous = (pid=='3E3782BA' and old==row.get('previous_exact'))
                assert old.strip()==row['old'].strip() or accepted_previous,(pid,'unexpected source text',old,row['old'])
                replace_text(p,row['new'])
                status='repaired'
            records.append({'para_id':pid,'status':status,'old':old,'new':row['new']})
        outxml=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
        with ZipFile(a.dst,'w') as zout:
            zout.comment=zin.comment
            for info in zin.infolist():
                zout.writestr(copy(info),outxml if info.filename==DOC else zin.read(info.filename))
    with ZipFile(a.dst) as z:
        assert z.testzip() is None
        root=E.fromstring(z.read(DOC),E.XMLParser(huge_tree=True))
        by_pid={p.get(W14+'paraId'):p for p in root.iter(W+'p') if p.get(W14+'paraId')}
        for row in spec['replacements']:
            assert ptext(by_pid[row['para_id']])==row['new'],row['para_id']
    result={'status':'verified','repairs':len(records),'records':records,'sha256':hashlib.sha256(a.dst.read_bytes()).hexdigest()}
    a.report.parent.mkdir(parents=True,exist_ok=True)
    a.report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:v for k,v in result.items() if k!='records'},ensure_ascii=False))
if __name__=='__main__':
    main()
