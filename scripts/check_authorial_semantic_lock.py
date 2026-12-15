#!/usr/bin/env python3
"""Deterministic semantic/terminology guard for authorial prose rewrites."""
from __future__ import annotations
import argparse,json,re
from collections import Counter
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
DEFAULT_LOCK=ROOT/'review/authorial-terminology-lock.json'
DIAC=re.compile(r'[\u064b-\u065f\u0670]')
REF_RE=re.compile(
    r'\b(?:قبلي|القضية|قضية|الوصل|وصل|الإلزام|الالزام|إلزام|تعريف|المبرهنة|المبرهنه|مبرهنة|مبرهنه|الخطوة|الخطوات|م|ت|ق)\s*'
    r'(?:ناقص\s*)?[0-9٠-٩۰-۹]+(?:[٫.\-/][0-9٠-٩۰-۹]+)*'
)
NUM_RE=re.compile(r'[0-9٠-٩۰-۹]+(?:[٫.\-/][0-9٠-٩۰-۹]+)*')

def norm(s:str)->str:
    s=DIAC.sub('',s or '')
    s=s.replace('أ','ا').replace('إ','ا').replace('آ','ا').replace('ى','ي')
    s=s.replace('ـ','')
    return re.sub(r'\s+',' ',s).strip().lower()

def count_phrase(text:str,phrase:str)->int:
    return len(re.findall(r'(?<![\u0600-\u06ff])'+re.escape(norm(phrase))+r'(?![\u0600-\u06ff])',norm(text)))

def atoms(text:str,lock:dict)->dict:
    n=norm(text)
    locked={}
    for term in [*lock.get('core_terms',[]),*lock.get('locked_phrases',[])]:
        c=count_phrase(n,term)
        if c: locked[norm(term)]=c
    logical={norm(x):count_phrase(n,x) for x in lock.get('hard_logical_markers',[])}
    logical={k:v for k,v in logical.items() if v}
    scope={norm(x):count_phrase(n,x) for x in lock.get('scope_phrases',[])}
    scope={k:v for k,v in scope.items() if v}
    refs=Counter(norm(x) for x in REF_RE.findall(text or ''))
    nums=Counter(x.translate(str.maketrans('٠١٢٣٤٥٦٧٨٩۰۱۲۳۴۵۶۷۸۹','01234567890123456789')) for x in NUM_RE.findall(text or ''))
    return {'locked_terms':locked,'logical':logical,'scope':scope,'references':dict(refs),'numbers':dict(nums)}

def compare(source:str,candidate:str,lock:dict)->dict:
    a=atoms(source,lock);b=atoms(candidate,lock)
    failures=[]
    for t in a['locked_terms']:
        if not count_phrase(candidate,t):
            failures.append({'kind':'locked_term_removed','atom':t})
    source_locked=set(a['locked_terms'])
    for t in b['locked_terms']:
        if t not in source_locked:
            failures.append({'kind':'locked_term_introduced','atom':t})
    if a['references']!=b['references']:
        failures.append({'kind':'references_changed','before':a['references'],'after':b['references']})
    if a['numbers']!=b['numbers']:
        failures.append({'kind':'numbers_changed','before':a['numbers'],'after':b['numbers']})
    if a['logical']!=b['logical']:
        failures.append({'kind':'hard_logical_markers_changed','before':a['logical'],'after':b['logical']})
    # Scope phrases may be legitimately recast in ordinary prose, so they are reported,
    # not fatal. In proof-surface mode callers can promote this warning to failure.
    warnings=[]
    if a['scope']!=b['scope']:
        warnings.append({'kind':'scope_markers_changed','before':a['scope'],'after':b['scope']})
    return {'ok':not failures,'failures':failures,'warnings':warnings,'before':a,'after':b}

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--source')
    ap.add_argument('--candidate')
    ap.add_argument('--pair-json',type=Path)
    ap.add_argument('--lock',type=Path,default=DEFAULT_LOCK)
    ap.add_argument('--strict-scope',action='store_true')
    ap.add_argument('--report',type=Path)
    a=ap.parse_args()
    lock=json.loads(a.lock.read_text(encoding='utf-8'))
    if a.pair_json:
        p=json.loads(a.pair_json.read_text(encoding='utf-8'));source=p['source'];candidate=p['candidate']
    else:
        source=a.source or '';candidate=a.candidate or ''
    result=compare(source,candidate,lock)
    if a.strict_scope and result['warnings']:
        result['failures'].extend(result['warnings']);result['warnings']=[];result['ok']=False
    if a.report:
        a.report.parent.mkdir(parents=True,exist_ok=True);a.report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(result,ensure_ascii=False))
    raise SystemExit(0 if result['ok'] else 2)

if __name__=='__main__':
    main()
