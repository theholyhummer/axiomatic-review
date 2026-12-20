#!/usr/bin/env python3
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import json,re,sys

ROOT=Path(__file__).resolve().parents[1]
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
P='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
DOC='word/document.xml'
CAP='ObligationFitch'
D=r'[0-9٠-٩۰-۹]'

def txt(p):
    return ''.join(t.text or '' for t in p.iter(W+'t')).strip()

def numbered(p):
    return re.match(r'^\s*'+D+r'+(?:\s|[:：.)\-])',txt(p)) is not None

def obligation_pids():
    out=set()
    for line in (ROOT/'data/paragraphs.jsonl').open(encoding='utf-8'):
        r=json.loads(line)
        if r.get('part')=='word/document.xml' and 15431<=r.get('index',0)<=17653:
            out.add(r['para_id'])
    return out

def table_caption(tbl):
    x=tbl.find(W+'tblPr/'+W+'tblCaption')
    return x.get(W+'val') if x is not None else None

def check(docx,report_path=None):
    from apply_obligation_thirteen import cfg,verify
    newids={r['pid'] for r in cfg()['rows']}
    pids=obligation_pids()
    with ZipFile(docx) as z:
        root=E.fromstring(z.read(DOC))
    by={p.get(P):p for p in root.iter(W+'p') if p.get(P)}
    missing=pids-set(by)
    assert not missing,sorted(missing)[:20]
    numbered_pids={pid for pid in pids if numbered(by[pid])}
    carrier_pids=set()
    carriers=[]
    for tbl in root.iter(W+'tbl'):
        if table_caption(tbl)!=CAP:
            continue
        ids={p.get(P) for p in tbl.iter(W+'p') if p.get(P)}
        if ids & newids:
            assert ids<=newids,('new carrier escaped scope',ids-newids)
            continue
        assert ids<=pids,(CAP,'escaped obligation scope',sorted(ids-pids)[:20])
        rows=sum(1 for p in tbl.iter(W+'p') if p.get(P) in numbered_pids)
        assert rows>0,(CAP,'empty carrier')
        carrier_pids|=ids
        carriers.append(rows)
    uncovered=numbered_pids-carrier_pids
    assert not uncovered,('numbered obligation steps outside ObligationFitch',sorted(uncovered)[:30])
    expected_guidance={f'76EE{x:04X}' for x in range(0x80,0x151,0x10)}
    expected_bodies={f'76EE{x:04X}' for x in range(0x81,0x152,0x10)}
    assert expected_guidance<=set(by),sorted(expected_guidance-set(by))
    assert expected_bodies<=set(by),sorted(expected_bodies-set(by))
    if report_path:
        r=json.loads(Path(report_path).read_text(encoding='utf-8'))
        assert r['units']==[f'obligation:{i}' for i in range(1,14)]
        assert r['blocked_groups']==[]
        assert r['structural_scope_map_verified'] is True
        assert r['parallel_tables_styled']==0
        assert len(r['guidance'])==13
        assert r['numbered_linear_steps_checked']==len(numbered_pids),(r['numbered_linear_steps_checked'],len(numbered_pids))
    result={
      'status':'verified',
      'obligations':13,
      'numbered_steps':len(numbered_pids),
      'fitch_carriers':len(carriers),
      'fitch_rows':sum(carriers),
      'uncovered_numbered_steps':0,
      'escaped_scope_paragraphs':0,
      'guidance_units':13
    }
    addition=verify(docx,require=Path(docx).parent.name=='final-book',write_report=False)
    if addition is not None:
        result['added_obligation']=addition
        result['total_obligations']=14
    print(json.dumps(result,ensure_ascii=False))
    return result

if __name__=='__main__':
    doc=Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/'edits/r2-reviewed.docx'
    report=Path(sys.argv[2]) if len(sys.argv)>2 else None
    check(doc,report)
