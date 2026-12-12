#!/usr/bin/env python3
import argparse,json,importlib.util,re
from copy import deepcopy
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("div",HERE/"apply_remaining_exhaustive_divisions.py")
div=importlib.util.module_from_spec(spec)
spec.loader.exec_module(div)
W=div.W
P=div.PID
DIG=str.maketrans('٠١٢٣٤٥٦٧٨٩','0123456789')
FIRST=[str(i) for i in range(20)]

def txt(x):
    return ''.join(t.text or '' for t in x.iter(W+'t')).strip()

def style(p):
    q=p.find(W+'pPr/'+W+'pStyle')
    return q.get(W+'val','') if q is not None else ''

def canonical_ranges(root):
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
    assert not missing,('missing canonical connection boundaries',missing)
    assert [starts[n] for n in range(21)]==sorted(starts[n] for n in range(21)),starts
    return [(str(n),starts[n],starts[n+1]) for n in range(20)]

def scoped_children(root):
    body=root.find(W+'body')
    kids=list(body)
    return [(label,kids[a:b]) for label,a,b in canonical_ranges(root)]

def target_tables(root):
    out=[]
    for label,items in scoped_children(root):
        for ch in items:
            if ch.tag==W+'tbl' and div.cap(ch) in div.TARGET_CAPS:
                out.append((label,ch))
    return out

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('word',type=Path)
    ap.add_argument('--out',type=Path,required=True)
    a=ap.parse_args()
    with ZipFile(a.word) as z:
        assert z.testzip() is None
        root=E.fromstring(z.read('word/document.xml'))

    raw=scoped_children(root)
    all_tables={n:0 for n in FIRST}
    captions={n:{} for n in FIRST}
    existing={n:0 for n in FIRST}
    for n,items in raw:
        for ch in items:
            if ch.tag!=W+'tbl':
                continue
            all_tables[n]+=1
            cp=div.cap(ch)
            captions[n][cp]=captions[n].get(cp,0)+1
            existing[n]+=sum(1 for x in ch.iter(W+'tbl') if div.cap(x)=='ContinuationExhaustiveDivision')

    work=deepcopy(root)
    stripped=div.strip_existing(work)
    targets=target_tables(work)
    selected={n:0 for n in FIRST}
    for n,t in targets:
        selected[n]+=1

    result={
      'range':'canonical-connections-0-through-19',
      'numbering_mode':'canonical_zero_based',
      'connections':FIRST,
      'all_tables_by_connection':all_tables,
      'captions_by_connection':captions,
      'selected_fitch_tables_by_connection':selected,
      'existing_divisions_by_connection':existing,
      'all_continuation_divisions_stripped_in_memory':stripped,
      'candidates':[]
    }
    for n,t in targets:
        rs=div.rows(t)
        for pi,row in enumerate(rs):
            if row['n'] is None or not div.explicit_candidate(row):
                continue
            st=div.structure(rs,pi)
            item={'connection':n,'caption':div.cap(t),'pid':row['pid'],'step':row['n'],'depth':row['depth'],'text':row['text'],'structure':None}
            if st is not None:
                item['structure']={
                  'kind':st['kind'],'merge':st['merge'],
                  'branch1_first':rs[st['a']]['n'],
                  'branch2_first':rs[st['b']]['n'],
                  'common_step':rs[st['e']]['n'] if st['e']<len(rs) else None
                }
            else:
                item['context']=[{'step':x['n'],'pid':x['pid'],'depth':x['depth'],'opening':x['opening'],'text':x['text']} for x in rs[pi:min(len(rs),pi+14)]]
            result['candidates'].append(item)

    result['candidate_count']=len(result['candidates'])
    result['structured_count']=sum(x['structure'] is not None for x in result['candidates'])
    result['unstructured_count']=sum(x['structure'] is None for x in result['candidates'])
    result['structured_by_connection']={n:sum(x['connection']==n and x['structure'] is not None for x in result['candidates']) for n in FIRST}
    result['unstructured_by_connection']={n:sum(x['connection']==n and x['structure'] is None for x in result['candidates']) for n in FIRST}
    a.out.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:v for k,v in result.items() if k!='candidates'},ensure_ascii=False))

if __name__=='__main__':
    main()
