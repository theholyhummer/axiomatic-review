#!/usr/bin/env python3
from __future__ import annotations
import argparse,json,re
from pathlib import Path
from audit_arabic_ai_models import load_paragraphs

CASE_RE=re.compile(r"^القضي[هة]\s")
GENRES=[
 ("case_heading",re.compile(r"^القضي[هة]\s")),
 ("proof_heading",re.compile(r"^البرهان\s*[:：]?$")),
 ("signal",re.compile(r"^إشارة|^اشارة")),
 ("prelude",re.compile(r"^تمهيد")),
 ("note",re.compile(r"^ملحوظة|^ملاحظة|^تنبيه")),
 ("objection",re.compile(r"^اعتراض")),
 ("answer",re.compile(r"^الجواب")),
 ("definitions",re.compile(r"^التعريفات")),
 ("postulates",re.compile(r"^المسلمات")),
]
def genre(t:str)->str:
    for name,rx in GENRES:
        if rx.search(t): return name
    return "protected_proof" if False else "main"

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("docx",type=Path)
    ap.add_argument("--start-para-id",default="2BAF6E24")
    ap.add_argument("--end-para-id",default="2DF4A8D8")
    ap.add_argument("--report",type=Path,required=True)
    a=ap.parse_args()
    ps=load_paragraphs(a.docx)
    ids=[p.para_id for p in ps]
    lo=ids.index(a.start_para_id); hi=ids.index(a.end_para_id)
    scoped=ps[lo:hi]
    records=[]; counts={}
    for p in scoped:
        g=genre(p.text)
        if p.protected and g=="main": g="protected_proof"
        counts[g]=counts.get(g,0)+1
        records.append({
          "ordinal":p.ordinal,"para_id":p.para_id,"locator":p.locator,
          "source_index":p.source_index,"genre":g,"protected":p.protected,
          "protection_reasons":p.protection_reasons,"words":p.words,"text":p.text
        })
    case_heads=[r for r in records if r["genre"]=="case_heading"]
    report={"scope":"cases_-2_to_24","start_para_id":a.start_para_id,"end_para_id":a.end_para_id,
            "paragraphs":len(records),"case_heading_count":len(case_heads),
            "case_headings":[{"para_id":r["para_id"],"locator":r["locator"],"text":r["text"]} for r in case_heads],
            "counts":counts,"records":records}
    a.report.parent.mkdir(parents=True,exist_ok=True)
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    print(json.dumps({"paragraphs":len(records),"case_heading_count":len(case_heads),"counts":counts},ensure_ascii=False))
if __name__=="__main__": main()
