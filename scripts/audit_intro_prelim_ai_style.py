#!/usr/bin/env python3
"""Audit author-requested AI-style prose patterns in the introduction and preliminaries.

This pass is diagnostic. It reads stable paraIds from data/paragraphs.jsonl and scans
only original introduction paragraphs (source index <= 373) and preliminaries
(source index 374..2952). It does not rewrite proof content.
"""
from __future__ import annotations
import argparse
import json
import re
from collections import Counter
from pathlib import Path
from xml.etree import ElementTree as ET
from zipfile import ZipFile

ROOT=Path(__file__).resolve().parents[1]
DATA=ROOT/'data/paragraphs.jsonl'
DOC='word/document.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'

DIACRITICS=re.compile(r'[\u0610-\u061A\u064B-\u065F\u0670\u06D6-\u06ED]')
TRANS=str.maketrans({'أ':'ا','إ':'ا','آ':'ا','ٱ':'ا','ى':'ي'})

PATTERNS={
 'not_merely': re.compile(r'(?<!\w)(?:و|ف)?لا\s+(?:يكون\s+)?مجرد(?=\s|[،,:؛.)])'),
 'not_by_mere_review': re.compile(r'(?<!\w)(?:و|ف)?لا\s+[^،؛.!؟]{0,32}\s+بمجرد(?=\s|[،,:؛.)])'),
 'conclusion_stamp': re.compile(
   r'(?<!\\w)(?:فثبتت?|فيثبت|فلزم(?:ت)?|فيلزم|فينتج(?:\\s+ان)?|فيترتب|'
   r'وبذلك\\s+يثبت|ومن\\s+ثم\\s+يثبت|وعليه\\s+يثبت|لهذا\\s+يثبت|لذلك\\s+يثبت|'
   r'ومن\\s+هنا\\s+يتبين|وبهذا\\s+يتضح)(?=\\s|[،,:؛.)])'
 ),
 'deictic_conclusion': re.compile(
   r'(?<!\w)(?:و?هذا\s+(?:يثبت|ينفي)|الامر\s+الذي\s+يثبت|ما\s+يثبت\s+ان)(?=\s|[،,:؛.)])'
 ),
 'repeated_negation': re.compile(
   r'(?<!\w)لا\s+[^،؛.!؟]{1,85}?\s+(?:ولا|لا)\s+[^،؛.!؟]{1,85}(?=[،؛.!؟]|$)'
 ),
 'positive_negative_balance': re.compile(
   r'(?<!\w)يثبت\s+[^،؛.!؟]{1,90}?(?:لكن|ولا|بينما|مع\s+نفي)\s+'
   r'(?:ينفي|ينفى|لا\s+يثبت|ينتفي|نفي)\b[^،؛.!؟]{0,90}'
 ),
}

def norm(s:str)->str:
    return DIACRITICS.sub('',s).translate(TRANS)

def text(p):
    return ''.join(t.text or '' for t in p.iter(W+'t')).strip()

def source_map():
    out={}
    for line in DATA.read_text(encoding='utf-8').splitlines():
        if not line:
            continue
        row=json.loads(line)
        pid=row.get('para_id')
        idx=row.get('index')
        if pid and isinstance(idx,int):
            out[pid]=(idx,row.get('id'))
    return out

def scope_for(idx:int):
    if idx<=373:
        return 'introduction'
    if 374<=idx<=2952:
        return 'preliminaries'
    return None

def audit(docx:Path,report:Path,fail_on_hits:bool):
    sm=source_map()
    with ZipFile(docx) as z:
        root=ET.fromstring(z.read(DOC))
    records=[];counts=Counter();scope_counts=Counter();scanned=Counter()
    for ordinal,p in enumerate(root.iter(W+'p'),1):
        pid=p.get(W14+'paraId')
        if not pid or pid not in sm:
            continue
        idx,locator=sm[pid]
        scope=scope_for(idx)
        if not scope:
            continue
        raw=text(p)
        if not raw:
            continue
        scanned[scope]+=1
        n=norm(raw)
        cats={}
        for name,rg in PATTERNS.items():
            ms=[{'match':m.group(0),'start':m.start(),'end':m.end()} for m in rg.finditer(n)]
            if ms:
                cats[name]=ms
                counts[name]+=len(ms)
                scope_counts[(scope,name)]+=len(ms)
        if cats:
            records.append({
              'scope':scope,'source_index':idx,'locator':locator,'para_id':pid,
              'ordinal':ordinal,'text':raw,'categories':cats
            })
    result={
      'status':'clean' if not records else 'review_required',
      'scanned':dict(scanned),
      'candidate_paragraphs':len(records),
      'pattern_hits':dict(counts),
      'scope_pattern_hits':{
        scope:{name:scope_counts[(scope,name)] for name in PATTERNS}
        for scope in ('introduction','preliminaries')
      },
      'records':records,
      'policy':'author-requested contextual AI-style cleanup; every rewrite must preserve proof scope, force, references, and anchors'
    }
    report.parent.mkdir(parents=True,exist_ok=True)
    report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:v for k,v in result.items() if k!='records'},ensure_ascii=False))
    for rec in records:
        print(json.dumps(rec,ensure_ascii=False))
    if fail_on_hits and records:
        raise SystemExit(2)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('docx',type=Path)
    ap.add_argument('--report',type=Path,required=True)
    ap.add_argument('--fail-on-hits',action='store_true')
    a=ap.parse_args()
    audit(a.docx,a.report,a.fail_on_hits)
