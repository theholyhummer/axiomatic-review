#!/usr/bin/env python3
from pathlib import Path
import argparse,json,re

ROOT=Path(__file__).resolve().parents[1]
SCOPE=ROOT/'formal/scope.tsv';BOOK=ROOT/'formal/BookProofs.lean'
BEGIN='# ethics-rebuild-scope-begin';END='# ethics-rebuild-scope-end'

def all_ids(row):
    out=[]
    for k,v in row.items():
        if k.endswith('_pid') and isinstance(v,str):out.append(v)
        elif k.endswith('_pids') and isinstance(v,list):out.extend(v)
    return out

def main():
    ap=argparse.ArgumentParser();ap.add_argument('ethics_report',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
    data=json.loads(a.ethics_report.read_text(encoding='utf-8'));scope=SCOPE.read_text(encoding='utf-8');book=BOOK.read_text(encoding='utf-8')
    assert BEGIN in scope and END in scope
    block=scope.split(BEGIN,1)[1].split(END,1)[0]
    lines=[x for x in block.splitlines() if x.strip() and not x.startswith('#')];assert len(lines)==10,len(lines)
    mapped=set();connections=[]
    for line in lines:
        parts=line.split('\t');assert len(parts)==3,parts
        decls,pids,desc=parts;ids=pids.split();mapped.update(ids)
        m=re.search(r'W(\d+)\.coverage',decls);assert m,(decls,desc);n=int(m.group(1));connections.append(n)
        assert f'namespace W{n}' in book,(n,'namespace missing')
        assert f'theorem coverage' in book,(n,'coverage theorem missing')
        for d in [x.strip() for x in decls.split(' and ')]:
            short=d.rsplit('.',1)[-1]
            assert re.search(rf'\b(?:theorem|def|inductive|structure)\s+{re.escape(short)}\b',book),(n,d)
    expected=set()
    for row in data['scope_rows']:expected.update(all_ids(row))
    assert connections==list(range(47,57)),connections
    assert mapped==expected,('scope mismatch',len(mapped),len(expected),sorted(expected-mapped)[:10],sorted(mapped-expected)[:10])
    result={'status':'verified','connections':connections,'mapped_para_ids':len(mapped),'bookproofs_only':True,'open_connection':51}
    a.report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(json.dumps(result,ensure_ascii=False))
if __name__=='__main__':main()
