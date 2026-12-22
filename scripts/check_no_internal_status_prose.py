#!/usr/bin/env python3
from __future__ import annotations
import argparse,json,re,unicodedata
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E

DOC='word/document.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'

MARKS=re.compile(r'[\u0610-\u061A\u064B-\u065F\u0670]')
WS=re.compile(r'\s+')

PATTERNS={
  "unproved_project_status": re.compile(r'\b(?:لم\s+نبرهن\b|لم\s+(?:يبرهن|تبرهن|يثبت|تثبت)\s+بعد\b|لم\s+(?:يبرهن|تبرهن|يثبت|تثبت)\s+سابقا\b|غير\s+مثبت\s+سابقا\b|غير\s+مبرهن\b)'),
  "future_proof_promise": re.compile(r'\b(?:سيبرهن|سنبرهن|سيثبت|سنثبت|سيتم\s+اثباته|سيتم\s+برهنته|سنثبتها|سيثبتها|سيبرهنها)\b'),
  "needs_future_proof": re.compile(r'\bيحتاج\s+برهانا(?:\s+(?:اخر|مستقلا|خارجا))?\b'),
  "open_status": re.compile(r'\b(?:بقي|يبقي|يبقى|تبقى|بقيت)\s+(?:[^.!؟؛\n]{0,60}\s+)?مفتوح(?:ا|ة)?\b|\bغير\s+(?:محسوم|مغلق)\b'),
  "incomplete_proof_status": re.compile(r'\b(?:لم\s+يستوف|لم\s+تستوف|غير\s+مستوف)\s+(?:البرهان|الدليل|الاثبات|الاشتقاق)'),
  "formal_tool_metalanguage": re.compile(r'(?i)(?<![A-Za-z])(?:Lean|\.lean\b|WaslFasl\.|SystemProof\b|SourceTheory\b|SampleSourceTheory\b|CenterConstitutionTheory\b)'),
}

def norm(s:str)->str:
    s=unicodedata.normalize('NFKC',s)
    s=MARKS.sub('',s)
    s=s.translate(str.maketrans('أإآٱى','ااااي'))
    return WS.sub(' ',s).strip()

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('docx',type=Path)
    ap.add_argument('--report',type=Path,required=True)
    a=ap.parse_args()
    with ZipFile(a.docx) as z:
        root=E.fromstring(z.read(DOC),E.XMLParser(huge_tree=True))
    # The author explicitly requested the two resource notices. They are
    # front/back matter, not proof prose. Verify their exact native anchors
    # and wording; exempt only the word Lean in these two notices.
    from review_frontmatter_notice import verify as verify_frontmatter, NOTICE_ID, APPENDIX_TEXT_ID, NOTICE, APPENDIX_TEXT
    frontmatter=verify_frontmatter(root)
    authorized={NOTICE_ID:NOTICE,APPENDIX_TEXT_ID:APPENDIX_TEXT} if frontmatter else {}
    hits=[]
    ordinal=0
    counts={k:0 for k in PATTERNS}
    for p in root.iter(W+'p'):
        ordinal+=1
        text=''.join(t.text or '' for t in p.iter(W+'t')).strip()
        if not text:
            continue
        n=norm(text)
        cats={}
        for name,rg in PATTERNS.items():
            if name=="formal_tool_metalanguage" and p.get(W14+'paraId') in authorized:
                assert text==authorized[p.get(W14+'paraId')]
                assert [m.group(0) for m in rg.finditer(n)]==["Lean"]
                continue
            ms=[m.group(0) for m in rg.finditer(n)]
            if ms:
                cats[name]=ms
                counts[name]+=len(ms)
        if cats:
            hits.append({
              'ordinal':ordinal,
              'para_id':p.get(W14+'paraId'),
              'text':text,
              'categories':cats,
            })
    result={
      'status':'verified' if not hits else 'failed',
      'mandatory':True,
      'hits':len(hits),
      'pattern_hits':counts,
      'records':hits,
      'policy':'project-status future-proof language and formal-tool metalanguage are forbidden in final book prose',
    }
    a.report.parent.mkdir(parents=True,exist_ok=True)
    a.report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(result,ensure_ascii=False))
    if hits:
        raise SystemExit(2)

if __name__=='__main__':
    main()
