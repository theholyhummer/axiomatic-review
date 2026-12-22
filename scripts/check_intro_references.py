#!/usr/bin/env python3
"""Verify introduction references against the reviewed canonical introduction plan."""
from __future__ import annotations
import argparse,json,re
from collections import Counter
from pathlib import Path
from xml.etree import ElementTree as ET
from zipfile import ZipFile
from apply_intro_polish import merge_old_and_current
from remove_ai_prose_patterns import FULL
from apply_canonical_book_numbering import CANONICAL_REFERENCE_ALIASES

ROOT=Path(__file__).resolve().parents[1]
DOC='word/document.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
DIGIT_TRANS=str.maketrans('٠١٢٣٤٥٦٧٨٩۰۱۲۳۴۵۶۷۸۹','01234567890123456789')

LABEL=r'(?:ناقص\s*[٠-٩۰-۹0-9]+|[-−]\s*[٠-٩۰-۹0-9]+|[٠-٩۰-۹0-9]+(?:[٫.,،][٠-٩۰-۹0-9]+)?)'
KIND_PATTERNS=[
 ('preliminary_named',re.compile(r'\bقبلي\s+(حجية\s+المنطق|الانتقال)\b')),
 ('preliminary',re.compile(r'\bقبلي\s+('+LABEL+r')')),
 ('proposition',re.compile(r'\b(?:القضية|قضية)\s+('+LABEL+r')')),
 ('connection_group',re.compile(r'\b(?:الوصلان|الوصلين|الوصول)\s+([^؛:()]{1,45})')),
 ('connection',re.compile(r'\b(?:الوصل|وصل)\s+('+LABEL+r')')),
 ('obligation',re.compile(r'\b(?:الإلزام|الالزام|إلزام)\s+([٠-٩۰-۹0-9]+)')),
 ('chapter',re.compile(r'\bالباب\s+('+LABEL+r')')),
]
NUM=re.compile(LABEL)

def normnum(x:str)->str:
    s=x.translate(DIGIT_TRANS).replace('٫','.').replace('،','.').replace(',','.').replace('−','-').strip()
    s=re.sub(r'^ناقص\s*','-',s)
    return re.sub(r'\s+','',s)

LEGACY_MAP_PATH=ROOT/'review/book-renumbering-legacy-map.json'

def load_legacy_reference_map():
    data=json.loads(LEGACY_MAP_PATH.read_text(encoding='utf-8'))
    assert data.get('status')=='active_reference_provenance_for_canonical_intro',data.get('status')
    return data

def canonicalize_expected_references(counter:Counter,legacy:dict)->Counter:
    """Project the historical introduction plan through the immutable first-pass
    renumbering map.  The reviewed intro plan predates whole-book canonical
    numbering, so its integer labels are historical labels rather than current
    canonical labels."""
    out=Counter()
    series=legacy.get('series',{})
    chapters=legacy.get('chapters',{})
    kind_map={'obligation':'dialectical_obligation'}
    for (kind,label),count in counter.items():
        if kind=='preliminary_named':
            out[(kind,label)]+=count
            continue
        if kind=='chapter':
            mapped=chapters.get(label,label)
        else:
            table=series.get(kind_map.get(kind,kind),{})
            mapped=table.get(label,label)
            # Stable noninteger aliases remain a fallback for labels that were
            # never materialized in the immutable legacy map.
            mapped=CANONICAL_REFERENCE_ALIASES.get(kind,{}).get(str(mapped),mapped)
        out[(kind,str(mapped))]+=count
    return out

def canonicalize_actual_references(counter:Counter)->Counter:
    """The Word under test is already canonical.  Never feed its integer labels
    back through the historical map; doing so creates a false second-pass
    renumbering such as canonical connection 22 -> historical target 31."""
    out=Counter()
    for (kind,label),count in counter.items():
        mapped=CANONICAL_REFERENCE_ALIASES.get(kind,{}).get(label,label)
        out[(kind,str(mapped))]+=count
    return out

def references(text:str):
    spans=[];out=[]
    for kind,rg in KIND_PATTERNS:
        for m in rg.finditer(text):
            if any(a<=m.start()<b for a,b in spans):
                continue
            spans.append((m.start(),m.end()))
            if kind=='preliminary_named':
                out.append((kind,re.sub(r'\s+',' ',m.group(1)).strip()))
            elif kind=='connection_group':
                nums=[normnum(x.group(0)) for x in NUM.finditer(m.group(1))]
                out.extend(('connection',n) for n in nums)
            else:
                out.append((kind,normnum(m.group(1))))
    return Counter(out)

def ptext(p):
    return ''.join(t.text or '' for t in p.iter(W+'t')).strip()

def check(docx:Path,report:Path):
    plan=json.loads((ROOT/'review/intro-reference-plan.json').read_text(encoding='utf-8'))
    assert plan.get('scope')=='intro_reference_plan'
    current=json.loads((ROOT/'review/intro-polish.json').read_text(encoding='utf-8'))
    assert current.get('scope')=='intro'
    source_by_id={r['id']:r.get('source','') for r in current['records']}
    assert set(source_by_id)=={r['id'] for r in plan['records']}
    legacy=load_legacy_reference_map()
    assert legacy.get('source_commit')=='eef8ba04018fc91efffd45a73b396568b81dc9f2'
    expected={}
    for r in plan['records']:
        # merge_old_and_current canonicalizes the historical source exactly
        # once through book-renumbering-legacy-map.json.  The merged text is
        # therefore already in canonical integer space here.  Applying the
        # historical series map again would corrupt canonical labels
        # (for example 22 -> 31).
        merged,_=merge_old_and_current(source_by_id[r['id']],r.get('text',''))
        final_text=FULL.get(r['id'],merged)
        expected[r['id']]=canonicalize_actual_references(references(final_text))
    with ZipFile(docx) as z:root=ET.fromstring(z.read(DOC))
    # Author-requested late insertion has a separately frozen reference plan.
    # The upstream introduction stage precedes this insertion; when present,
    # validate its exact text and its predeclared canonical reference atoms.
    from review_differentiation_intro import load as load_differentiation
    entry=load_differentiation()['intro']
    added=[p for p in root.iter(W+'p') if p.get(W14+'paraId')==entry['para_id']]
    assert len(added)<=1
    if added:
        from review_philosopher_differentiation import load as load_comparison
        comparison=load_comparison()
        assert ptext(added[0]) in (entry['text'],comparison['new'])
        assert [x.text or '' for x in added[0].iter(W+'t')]==[ptext(added[0]),'','','']
        extra=Counter({(r['kind'],r['label']):r['count'] for r in entry['refs']})
        assert canonicalize_actual_references(references(entry['text']))==extra
        expected[entry['para_id']]=extra
    from review_newton_method import load as load_newton
    newton=load_newton()
    newton_paras=[p for p in root.iter(W+'p') if p.get(W14+'paraId')==newton['para_id']]
    assert len(newton_paras)<=1
    if newton_paras:
        newton_p=newton_paras[0]
        body=list(root.find(W+"body"));i=body.index(newton_p)
        assert body[i-1].get(W14+"paraId")==newton["after"] and body[i+1].get(W14+"paraId")==newton["before"]
        assert ptext(newton_p)==newton["text"] and [t.text or "" for t in newton_p.iter(W+"t")]==[newton["text"]]
        # The external date/title is not an internal book reference.
        assert not canonicalize_actual_references(references(newton['text']))
        expected[newton['para_id']]=Counter()
    from review_intro_jabri_critique import load as load_jabri_critique
    jabri=load_jabri_critique();jabri_rows=jabri['paragraphs']
    jabri_ids={r['para_id'] for r in jabri_rows}
    jabri_paras=[p for p in root.iter(W+'p') if p.get(W14+'paraId') in jabri_ids]
    if jabri_paras:
        assert len(jabri_paras)==len(jabri_rows)
        body=list(root.find(W+'body'));i=body.index(jabri_paras[0])
        assert body[i-1].get(W14+'paraId')==jabri['after']
        assert body[i+len(jabri_paras)].get(W14+'paraId')==newton['para_id']
        assert body[i+len(jabri_paras)+1].get(W14+'paraId')==jabri['before']
        assert body[i:i+len(jabri_paras)]==jabri_paras
        for p,row in zip(jabri_paras,jabri_rows,strict=True):
            assert p.get(W14+'paraId')==row['para_id'] and ptext(p)==row['text']
            assert [t.text or '' for t in p.iter(W+'t')]==[row['text']]
            declared=Counter({(r['kind'],r['label']):r['count'] for r in row['canonical_references']})
            assert declared==Counter({('connection','51'):1}),declared
            assert canonicalize_actual_references(references(row['text']))==declared
            headings=[v for v in root.iter(W+'p') if v.get(W14+'paraId')==jabri['psychology_reference']['heading_para_id']]
            assert len(headings)==1 and ptext(headings[0])=='الوصل ٥١'
            expected[row['para_id']]=declared
    actual={}
    for p in root.iter(W+'p'):
        pid=p.get(W14+'paraId')
        if pid in expected:actual[pid]=canonicalize_actual_references(references(ptext(p)))
    missing=sorted(set(expected)-set(actual))
    mismatches=[]
    for pid in sorted(set(expected)&set(actual)):
        if expected[pid]!=actual[pid]:
            row=next((x for x in plan['records'] if x['id']==pid),{'id':pid})
            mismatches.append({'para_id':pid,'index':row.get('index'),
              'expected':sorted([list(k)+[v] for k,v in expected[pid].items()]),
              'actual':sorted([list(k)+[v] for k,v in actual[pid].items()])})
    assert not missing,missing
    assert not mismatches,mismatches[:20]
    result={'status':'verified','paragraphs_checked':len(expected),
      'reference_bearing_paragraphs':sum(bool(v) for v in expected.values()),
      'reference_atoms':sum(sum(v.values()) for v in expected.values()),
      'missing_para_ids':missing,'mismatches':mismatches,
      'basis':'historical source projected exactly once inside merge_old_and_current through the immutable legacy-to-canonical map; checker and actual Word then remain in canonical label space'}
    report.parent.mkdir(parents=True,exist_ok=True)
    report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(result,ensure_ascii=False))

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('docx',type=Path);ap.add_argument('--report',type=Path,required=True)
    a=ap.parse_args();check(a.docx,a.report)
