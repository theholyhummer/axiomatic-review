#!/usr/bin/env python3
"""Strict AI-prose gate for the first three canonical chapters."""
from __future__ import annotations
import argparse,json,re
from collections import Counter
from pathlib import Path
from xml.etree import ElementTree as ET
from zipfile import ZipFile
DOC="word/document.xml";W="{http://schemas.openxmlformats.org/wordprocessingml/2006/main}";W14="{http://schemas.microsoft.com/office/word/2010/wordml}"
THIRD_PID="421FE9E6";APPENDIX_PID="3E56F3E9";CONTINUATION_PID="7ABC034D";FOURTH_PID="7E455330"
FORMAL_START=re.compile(r"^\s*(?:[٠-٩0-9]+(?:[.)،:]|\s)|[متق]\s*[٠-٩0-9]+\*?\s|اعتراض\b|الجواب\b|بالخلف\b|لنفرض\b)")
DIACRITICS=re.compile(r"[\u0610-\u061A\u064B-\u065F\u0670\u06D6-\u06ED]");TRANSLATE=str.maketrans({"أ":"ا","إ":"ا","آ":"ا","ٱ":"ا","ى":"ي"})
FORMAL_CONCLUSION_PATTERNS={
"formulaic_proof_conclusion":re.compile(r"(?<!\w)(?:فثبت(?:ت)?|فلزم(?:ت)?|فيلزم|فينتج(?:\s+ان)?|فيترتب)(?=\s|[،,:؛.)])"),
"formulaic_meta_conclusion":re.compile(r"(?<!\w)(?:(?:وبذلك|وعليه|لذلك|لهذا|ومن ثم)\s+يثبت|وهذا\s+(?:يثبت|ينفي)|ومن\s+هنا\s+يتبين|وبهذا\s+يتضح)(?=\s|[،,:؛.)])")}
PATTERNS={
"metadiscourse":re.compile(r"(?<!\w)[وف]?(?:سنرى|سنوضح|سنناقش|سنعود|سنبين|سنقوم(?:\s+ب)?|سننتقل|سنذكر|سنفصل|سياتي بيان|كما سن(?:رى|وضح|بين|ناقش|عود))(?=\s|[،,:؛.)])"),
"generic_frame":re.compile(r"(?<!\w)[وف]?(?:في هذا السياق|ضمن هذا الاطار|على هذا المستوى|من هذا المنظور|يمكن القول|بمعنى اخر|من المهم|من الجدير بالذكر|من اللافت|تجدر الاشاره|لا شك)(?=\s|[،,:؛.)])"),
"touring_reader":re.compile(r"(?<!\w)[وف]?(?:نصل الى|نعود الى|نمر الى|نتجه الى|ننتقل الى|يفتح الطريق الى|يمهد الطريق الى)(?=\s|[،,:؛.)])"),
"vague_deictic":re.compile(r"(?<!\w)(?:و?هذا (?:يشكل|يمثل|يعكس|يكشف|يوضح|يبين|يبرز|يعني)|(?:يشكل|يمثل|يعكس|يكشف|يوضح|يبين|يبرز) هذا)(?=\s|[،,:؛.)])"),
"rephrase_marker":re.compile(r"(?<!\w)(?:وب?عباره اخرى|بعباره اخرى|وهذا يعني ان)(?=\s|[،,:؛.)])"),
"recurrent_guidance_template":re.compile(r"(?<!\w)(?:وعند استعمال النتيجه|عند استعمال النتيجه|وتفيد النتيجه|تفيد النتيجه|وثمره الوصل|ثمره الوصل|ومن هذه النتيجه|من هذه النتيجه)(?=\s|[،,:؛.)])"),
"balanced_proof_negation":re.compile(r"(?<!\w)(?:يثبت|تثبت)\b[^.؟!\n]{0,180}?\b(?:ولا|فلا|ولكن\s+لا|لكن\s+لا)\s+(?:يثبت|تثبت)\b")}
MAX_LONG_SENTENCE_REPEAT=8
def text(p):return "".join(t.text or "" for t in p.iter(W+"t")).strip()
def style(p):
 n=p.find(W+"pPr/"+W+"pStyle");return n.get(W+"val") if n is not None else ""
def norm(s):return DIACRITICS.sub("",s).translate(TRANSLATE)
def sentence_key(s):return re.sub(r"\s+"," ",norm(s)).strip()
def check(docx:Path,report:Path):
 with ZipFile(docx) as z:root=ET.fromstring(z.read(DOC))
 paragraphs=[]
 for ordinal,p in enumerate(root.iter(W+"p"),1):
  t=text(p)
  if t:paragraphs.append({"ordinal":ordinal,"para_id":p.get(W14+"paraId"),"style":style(p),"text":t})
 starts=[p for p in paragraphs if p["text"]=="الباب الأول" and p["style"]=="Heading1"];seconds=[p for p in paragraphs if p["text"]=="الباب الثاني" and p["style"]=="Heading1"];thirds=[p for p in paragraphs if p["para_id"]==THIRD_PID];appendices=[p for p in paragraphs if p["para_id"]==APPENDIX_PID];continuations=[p for p in paragraphs if p["para_id"]==CONTINUATION_PID];fourths=[p for p in paragraphs if p["para_id"]==FOURTH_PID]
 assert len(starts)==len(seconds)==len(thirds)==len(appendices)==len(continuations)==len(fourths)==1,(starts,seconds,thirds,appendices,continuations,fourths)
 start,second,third,appendix,continuation,fourth=starts[0]["ordinal"],seconds[0]["ordinal"],thirds[0]["ordinal"],appendices[0]["ordinal"],continuations[0]["ordinal"],fourths[0]["ordinal"];assert start<second<third<appendix<continuation<fourth,(start,second,third,appendix,continuation,fourth)
 records=[];counts={k:0 for k in {**FORMAL_CONCLUSION_PATTERNS,**PATTERNS}};scanned=formal_skipped=0
 stats={k:{"scanned_nonformal_paragraphs":0,"formal_paragraphs_excluded":0} for k in ("الباب الأول","الباب الثاني","الباب الثالث")}
 sentence_counts=Counter();sentence_samples={}
 for p in paragraphs:
  in_scope=(start<=p["ordinal"]<appendix) or (continuation<=p["ordinal"]<fourth)
  if not in_scope or p["style"].startswith("Heading"):continue
  t=p["text"];n=norm(t);chapter="الباب الأول" if p["ordinal"]<second else ("الباب الثالث" if third<=p["ordinal"]<appendix else "الباب الثاني");categories={}
  for name,rg in FORMAL_CONCLUSION_PATTERNS.items():
   matches=[m.group(0) for m in rg.finditer(n)]
   if matches:categories[name]=matches;counts[name]+=len(matches)
  for sent in re.split(r"(?<=[.؟؛])\s+",t):
   raw=sent.strip()
   if len(raw)<70 or "هذا هو فرض الخلف لنقيض المطلوب" in raw:continue
   key=sentence_key(raw);sentence_counts[key]+=1;sentence_samples.setdefault(key,raw)
  if FORMAL_START.match(t):
   formal_skipped+=1;stats[chapter]["formal_paragraphs_excluded"]+=1
   if categories:records.append({**p,"categories":categories})
   continue
  scanned+=1;stats[chapter]["scanned_nonformal_paragraphs"]+=1
  for name,rg in PATTERNS.items():
   matches=[m.group(0) for m in rg.finditer(n)]
   if matches:categories[name]=matches;counts[name]+=len(matches)
  if categories:records.append({**p,"categories":categories})
 repeated=[{"count":c,"text":sentence_samples[k]} for k,c in sentence_counts.most_common() if c>MAX_LONG_SENTENCE_REPEAT];counts["repeated_long_sentence"]=len(repeated)
 if repeated:records.extend({"category":"repeated_long_sentence",**r} for r in repeated[:40])
 if records:
  print(json.dumps({"status":"failed","records":records[:80]},ensure_ascii=False));raise AssertionError(("first-three-chapter prose hits",len(records),records[:20]))
 assert all(v["scanned_nonformal_paragraphs"]>0 for v in stats.values()),stats
 result={"status":"verified","range":{"start_heading":"الباب الأول","start_ordinal":start,"second_heading":"الباب الثاني","second_ordinal":second,"third_heading":"الباب الثالث","third_para_id":THIRD_PID,"third_ordinal":third,"appendix_para_id_excluded":APPENDIX_PID,"appendix_ordinal":appendix,"chapter_two_continuation_para_id":CONTINUATION_PID,"chapter_two_continuation_ordinal":continuation,"end_para_id_exclusive":FOURTH_PID,"end_ordinal":fourth},"scanned_nonformal_paragraphs":scanned,"formal_paragraphs_excluded":formal_skipped,"chapter_stats":stats,"pattern_hits":counts,"candidate_paragraphs":0,"max_long_sentence_repeat":max(sentence_counts.values(),default=0),"max_allowed_long_sentence_repeat":MAX_LONG_SENTENCE_REPEAT,"top_long_sentence_repetitions":[{"count":c,"text":sentence_samples[k]} for k,c in sentence_counts.most_common(12)],"policy":"contextual first-three-chapter prose cleanup with proof conclusions audited by inferential function and recurrent long boilerplate rejected"}
 report.parent.mkdir(parents=True,exist_ok=True);report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+"\n",encoding="utf-8");print(json.dumps(result,ensure_ascii=False))
if __name__=="__main__":
 ap=argparse.ArgumentParser();ap.add_argument("docx",type=Path);ap.add_argument("--report",type=Path,required=True);a=ap.parse_args();check(a.docx,a.report)
