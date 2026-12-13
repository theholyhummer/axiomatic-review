#!/usr/bin/env python3
"""Inventory AI-like discourse templates and introduction references in the reviewed Word book.

This is an audit only. It does not rewrite text. The report is source-addressable by
Word paraId and original document locator where available.
"""
from __future__ import annotations
import argparse,json,re
from collections import Counter,defaultdict
from pathlib import Path
from xml.etree import ElementTree as ET
from zipfile import ZipFile

W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
DOC='word/document.xml'
ROOT=Path(__file__).resolve().parents[1]
DATA=ROOT/'data/paragraphs.jsonl'

AR_NUM='0-9٠-٩'
PATTERNS={
 'transition_filler':[
   r'(?:(?<=^)|(?<=[.!؟؛]\s))(?:لهذا|لذلك|وبذلك|ومن هنا|وعليه|وعلى هذا الأساس|وبناء عليه|بناء على ذلك|في ضوء ذلك|ومن ثم|وبهذا|بهذا|من هذا المنطلق|والحاصل|وفي النهاية)(?=\s|[،,:؛])',
 ],
 'formulaic_assertion_stamp':[
   r'(?:(?<=^)|(?<=[.!؟؛:]\s))(?:ف?ثبتت?\s+(?:أن|ان)|[وف]?(?:يتبين|يتضح)\s+(?:أن|ان)|وهذا\s+يثبت\s+(?:أن|ان)|يثبت\s+(?:أن|ان))',
   r'(?:(?<=^)|(?<=[.!؟؛:]\s))(?:وبذلك|ومن ثم|وعليه|لذلك|لهذا|ومن هنا|وبهذا|بهذا)\s+(?:يثبت|يتبين|يتضح)\s+(?:أن|ان)',
   r'(?:(?<=^)|(?<=[.!؟؛:]\s))فثبتت?\s+(?:المبرهنة|القضية|النتيجة)\b',
 ],
 'vague_deictic':[
   r'\b(?:يشكل|يمثل|يعكس|يكشف|يوضح|يبين|يبرز) هذا\b',
   r'\bهذا (?:يشكل|يمثل|يعكس|يكشف|يوضح|يبين|يبرز|يسلط الضوء|يفتح الباب|يمهد الطريق)\b',
   r'\bوهذا (?:يعني|يبين|يوضح|يكشف|يعكس|يمثل|يشكل)\b',
 ],
 'generic_frame':[
   r'\b(?:في هذا السياق|ضمن هذا الإطار|على هذا المستوى|من هذا المنظور|بصورة عامة|بشكل عام|يمكن القول|من المهم|من الجدير بالذكر|من اللافت|تجدر الإشارة|لا شك)\b',
 ],
 'metadiscourse_navigation':[
   r'\b(?:سنرى|سنوضح|سنناقش|سنعود|ننتقل الآن|ننتقل الى|ننتقل إلى|يقودنا هذا|يأخذنا هذا|يمهد لما يأتي|كما سنرى|كما سنوضح|كما سنبين|سنبين|سيأتي بيان)\b',
 ],
 'rephrase_marker':[
   r'\b(?:بمعنى آخر|بعبارة أخرى|أي بعبارة أخرى|وهذا يعني أن|وهذا يعني ان)\b',
 ],
 'evaluative_padding':[
   r'\b(?:تحول جوهري|نقطة حاسمة|إشكال عميق|اشكال عميق|صورة متماسكة|بنية غنية|رؤية شاملة|مسألة مركزية|مساله مركزيه|بصورة حاسمة|بشكل حاسم|بشكل كامل|بصورة كاملة|بوضوح|تماما|تمامًا)\b',
 ],
 'touring_reader':[
   r'\b(?:نصل إلى|نصل الى|نعود إلى|نعود الى|نمر إلى|نمر الى|نتجه إلى|نتجه الى|يفتح الطريق إلى|يفتح الطريق الى|يمهد الطريق إلى|يمهد الطريق الى)\b',
 ],
 'abstract_nominalization':[
   r'\b(?:عملية التحديد|عملية الانتقال|بنية الانتقال|منظومة التفاعل|آلية الاشتغال|الية الاشتغال|عملية الاشتغال)\b',
 ],
}
COMPILED={k:[re.compile(p) for p in ps] for k,ps in PATTERNS.items()}
REF_RE=re.compile(r'\b(?P<kind>قبلي|القضية|قضية|الوصل|وصل|الإلزام|الالزام|إلزام|التناقض|تناقض)\s+(?P<label>[ناقص\s]*['+AR_NUM+r']+(?:[٫.]?['+AR_NUM+r']+)?)')

def ptext(p):
    return ''.join(t.text or '' for t in p.iter(W+'t')).strip()

def source_map():
    out={}
    for line in DATA.read_text(encoding='utf-8').splitlines():
        if not line: continue
        x=json.loads(line)
        pid=x.get('para_id')
        if pid: out[pid]={'locator':x.get('id'),'index':x.get('index'),'source_text':x.get('text','')}
    return out

def audit(docx:Path,out:Path):
    sm=source_map()
    with ZipFile(docx) as z:
        root=ET.fromstring(z.read(DOC))
    records=[]; counts=Counter(); intro_refs=[]; opening=Counter(); total=0
    for ordinal,p in enumerate(root.iter(W+'p'),1):
        text=ptext(p)
        if not text: continue
        total+=1
        pid=p.get(W14+'paraId')
        src=sm.get(pid,{})
        hitcats=defaultdict(list)
        for cat,regs in COMPILED.items():
            for rg in regs:
                for m in rg.finditer(text):
                    hitcats[cat].append({'match':m.group(0),'start':m.start(),'end':m.end()})
        # repeated sentence opening inventory
        for sent in re.split(r'(?<=[.!؟؛])\s+',text):
            s=sent.strip()
            if not s: continue
            first=' '.join(s.split()[:3])
            if len(first)>=5: opening[first]+=1
        if hitcats:
            rec={'ordinal':ordinal,'para_id':pid,'locator':src.get('locator'),'source_index':src.get('index'),
                 'text':text,'categories':dict(hitcats)}
            records.append(rec)
            for cat,v in hitcats.items(): counts[cat]+=len(v)
        idx=src.get('index')
        if isinstance(idx,int) and idx<=373:
            for m in REF_RE.finditer(text):
                intro_refs.append({'para_id':pid,'locator':src.get('locator'),'source_index':idx,
                                   'kind':m.group('kind'),'label':m.group('label'),'match':m.group(0),
                                   'start':m.start(),'end':m.end(),'text':text})
    repeated=[{'opening':k,'count':n} for k,n in opening.most_common(100) if n>=8]
    result={'status':'audited','document_paragraphs':total,'candidate_paragraphs':len(records),
            'pattern_hits':dict(counts),'records':records,'repeated_sentence_openings':repeated,
            'introduction_reference_count':len(intro_refs),'introduction_references':intro_refs,
            'policy':'inventory only; every rewrite requires contextual preservation of claim scope and proof function'}
    out.parent.mkdir(parents=True,exist_ok=True)
    out.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:v for k,v in result.items() if k not in {'records','introduction_references'}},ensure_ascii=False))
    for rec in records:
        if 'formulaic_assertion_stamp' in rec.get('categories',{}):
            print(json.dumps({'formulaic_record':rec},ensure_ascii=False))

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('docx',type=Path);ap.add_argument('--report',type=Path,required=True)
    a=ap.parse_args();audit(a.docx,a.report)
