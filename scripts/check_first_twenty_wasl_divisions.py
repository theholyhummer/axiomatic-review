#!/usr/bin/env python3
import argparse,json,re
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E

W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
PID=W14+'paraId'
DIG=str.maketrans('٠١٢٣٤٥٦٧٨٩','0123456789')
FIRST=[str(i) for i in range(20)]
MANUAL_REQUIRED={'09D68268','40401937','038E911D','29690CEB','46CD6717','4EFFEDF4','7224D9AA','5BAB52B9','62868829','3003D06E','25C6D5BB','6765EC24','78C43245','47A8A428','55DBFD47','5D270097','5B8BE13F','167BBCEE','22032681','0571D60A','03D1AA7E','76BA15FA'}

def txt(x):
    return ''.join(t.text or '' for t in x.iter(W+'t')).strip()

def style(p):
    q=p.find(W+'pPr/'+W+'pStyle')
    return q.get(W+'val','') if q is not None else ''

def cap(t):
    x=t.find(W+'tblPr/'+W+'tblCaption')
    return x.get(W+'val','') if x is not None else ''

TARGET_CAPS={'EarlyFitchContinuous','WaslFitchThroughTen','WaslFitchTenToTwenty','WaslFitchTwentyToThirtyFive','ChapterTwoHalfFitch','ObligationFitch','EthicsFitch'}

def owned_by_target_table(t):
    p=t.getparent()
    while p is not None:
        if p.tag==W+'tbl' and cap(p) in TARGET_CAPS:
            return True
        p=p.getparent()
    return False

def canonical_scopes(root):
    body=root.find(W+'body')
    kids=list(body)
    starts={}
    for i,ch in enumerate(kids):
        for p in ch.iter(W+'p'):
            if style(p)!='Heading3':
                continue
            m=re.fullmatch(r'الوصل\s+([٠-٩0-9]+)',txt(p))
            if not m:
                continue
            n=int(m.group(1).translate(DIG))
            if 0<=n<=20 and n not in starts:
                starts[n]=i
    missing=[n for n in range(21) if n not in starts]
    assert not missing,('missing canonical connection headings needed for first-twenty boundaries',missing)
    assert [starts[n] for n in range(21)]==sorted(starts[n] for n in range(21)),starts
    return [(str(n),starts[n],starts[n+1]) for n in range(20)]

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('word',type=Path)
    ap.add_argument('--report',type=Path,required=True)
    ap.add_argument('--repo',type=Path,default=Path('.'))
    a=ap.parse_args()
    r=json.loads(a.report.read_text(encoding='utf-8'))
    with ZipFile(a.word) as z:
        assert z.testzip() is None
        root=E.fromstring(z.read('word/document.xml'))
    body=root.find(W+'body')
    kids=list(body)
    got={}
    pids={}
    preserved_unmanaged={}
    for label,a0,b0 in canonical_scopes(root):
        region=kids[a0:b0]
        pids[label]={p.get(PID) for ch in region for p in ch.iter(W+'p') if p.get(PID)}
        tables=[t for ch in region for t in ch.iter(W+'tbl') if cap(t)=='ContinuationExhaustiveDivision']
        got[label]=len(tables)
        preserved_unmanaged[label]=sum(1 for t in tables if not owned_by_target_table(t))
    formatted={x['pid'] for x in r['formatted']}
    skipped={x['pid']:x for x in r['skipped']}
    total_continuation_divisions=sum(
        1 for t in root.iter(W+'tbl') if cap(t)=='ContinuationExhaustiveDivision'
    )
    report_covers_all=(r.get('formatted_count')==total_continuation_divisions)
    if report_covers_all:
        expected={k:len(formatted&pids[k]) for k in got}
    else:
        expected={k:len(formatted&pids[k])+preserved_unmanaged[k] for k in got}
    assert got==expected,(got,expected,preserved_unmanaged,report_covers_all)
    def preserved_native_division_after_trigger(trigger_pid):
        for i,ch in enumerate(kids):
            if ch.tag!=W+'p' or ch.get(PID)!=trigger_pid:
                continue
            saw_connector=False
            for nxt in kids[i+1:min(len(kids),i+4)]:
                if nxt.tag==W+'p':
                    break
                if nxt.tag!=W+'tbl':
                    continue
                cp=cap(nxt)
                if cp=='ContinuationDivisionConnector':
                    saw_connector=True
                    continue
                if cp=='ContinuationExhaustiveDivision':
                    return saw_connector
            return False
        return False

    preserved_manual={
        pid for pid in MANUAL_REQUIRED
        if pid not in formatted and preserved_native_division_after_trigger(pid)
    }
    unresolved=[
        pid for pid in MANUAL_REQUIRED
        if pid not in formatted
        and pid not in preserved_manual
        and skipped.get(pid,{}).get('reason')!='page_unsafe_parallel_branch_kept_linear'
    ]
    assert not unresolved,sorted(unresolved)
    print(json.dumps({
        'status':'ok',
        'numbering_mode':'canonical_zero_based',
        'first_twenty_connections':FIRST,
        'division_counts':got,
        'preserved_unmanaged_divisions':preserved_unmanaged,
        'report_covers_all_continuation_geometry':report_covers_all,
        'first_twenty_divisions':sum(got.values()),
        'manual_candidates_formatted':sum(pid in formatted for pid in MANUAL_REQUIRED),
        'manual_candidates_preserved_existing':len(preserved_manual),
        'page_safe_manual_linear':sum(
            pid not in formatted and pid not in preserved_manual
            for pid in MANUAL_REQUIRED
        )
    },ensure_ascii=False))

if __name__=='__main__':
    main()
