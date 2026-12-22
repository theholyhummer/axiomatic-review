#!/usr/bin/env python3
"""Final prose-variation gate for the generated Word document."""
from __future__ import annotations

import argparse
import json
import re
from collections import Counter
from pathlib import Path
from xml.etree import ElementTree as ET
from zipfile import ZipFile
from audit_ai_prose import COMPILED

DOC='word/document.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'

LEGACY_CH25='الجواب: يفرض الاعتراض'
LEGACY_XSCOPE='والجواب هناك جار هنا من الجهة نفسها؛ لأن مادة الاعتراض والانتقال الذي يدفعها متطابقان.'
REDUCTIO='هذا هو فرض الخلف لنقيض المطلوب'
TEMPLATED_ANSWER_OPENINGS=('حاصل','مفاد','تقرير','صورة')

def para_text(p):
    return ''.join((t.text or '') for t in p.iter(W+'t')).strip()

def check(docx:Path,report:Path):
    with ZipFile(docx) as z:
        root=ET.fromstring(z.read(DOC))
    paras=[para_text(p) for p in root.iter(W+'p')]
    paras=[p for p in paras if p]
    joined='\n'.join(paras)
    # Author's explicit editorial rule: questions are reserved for the actual
    # objections and proof apparatus, never for expository routing.  Check the
    # final native document, not merely the source replacement ledger.
    pid='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
    body=list(root.find(W+'body'))
    first=next(i for i,p in enumerate(body) if p.get(pid)=='5502E895')
    last=next(i for i,p in enumerate(body) if p.get(pid)=='40BC3025')
    assert first<last
    scoped={'intro':[para_text(p) for p in body[first:last] if p.tag==W+'p'],
            'prefaces':[para_text(p) for p in root.iter(W+'p') if (p.get(pid) or '').startswith(('6C0E','6C1E','6C2E','6C4E','76EE'))],
            'explanation_packets':[]}
    # The pre-cover document holds the same exact packet anchors as flat
    # paragraphs; the final document groups them into local SDTs. Audit the
    # full manifest of native anchors in both layouts, with no missing ids.
    from proof_explanation_appendix import rows as explanation_rows, REVIEW
    expected={k for row in explanation_rows(REVIEW) for k in row['pids']}
    actual={}
    for p in root.iter(W+'p'):
        k=p.get(pid)
        if k in expected:
            assert k not in actual,('duplicate proof explanation anchor',k)
            actual[k]=para_text(p)
    assert set(actual)==expected,('missing proof explanation anchors',expected-set(actual))
    scoped['explanation_packets']=list(actual.values())
    assert all(scoped.values())
    rhetorical_questions={k:sum(p.count('؟')+p.count('?') for p in v) for k,v in scoped.items()}
    forbidden_routing=['الآن يصير السؤال','يبدأ القسم بتحرير','الحق لا يضاد الحق']
    routing_hits={k:sum(p.count(q) for p in v for q in forbidden_routing) for k,v in scoped.items()}
    assert not any(rhetorical_questions.values()),rhetorical_questions
    assert not any(routing_hits.values()),routing_hits

    opening_counts={k:joined.count(f'الجواب: {k} الاعتراض') for k in TEMPLATED_ANSWER_OPENINGS}
    ai_pattern_counts={cat:sum(len(rg.findall(p)) for p in paras for rg in regs) for cat,regs in COMPILED.items()}
    legacy_ch25=joined.count(LEGACY_CH25)
    legacy_xscope=joined.count(LEGACY_XSCOPE)
    reductio=joined.count(REDUCTIO)

    long=Counter()
    for p in paras:
        for sent in re.split(r'(?<=[.؟؛])\s+',p):
            sent=sent.strip()
            if len(sent)<60:
                continue
            if REDUCTIO in sent:
                continue
            if re.match(r'^[متق]\s*[0-9٠-٩]+\b',sent):
                continue
            if sent.startswith('الأصل الوحيد:'):
                continue
            long[sent]+=1

    top=[{'count':n,'text':s} for s,n in long.most_common(20)]
    max_repeat=top[0]['count'] if top else 0

    assert legacy_ch25==0,legacy_ch25
    assert legacy_xscope==0,legacy_xscope
    assert all(v==0 for v in opening_counts.values()),opening_counts
    hard_ai_categories=('metadiscourse_navigation','touring_reader','rephrase_marker','vague_deictic')
    hard_ai_hits={k:ai_pattern_counts.get(k,0) for k in hard_ai_categories}
    assert all(v==0 for v in hard_ai_hits.values()),hard_ai_hits
    assert max_repeat<=25,(max_repeat,top[:5])

    result={
      'status':'verified',
      'paragraphs':len(paras),
      'editorial_question_marks':rhetorical_questions,
      'forbidden_expository_routing_hits':routing_hits,
      'legacy_chapter25_template_hits':legacy_ch25,
      'legacy_cross_scope_template_hits':legacy_xscope,
      'removed_templated_answer_openings':opening_counts,
      'ai_discourse_pattern_hits':ai_pattern_counts,
      'hard_ai_discourse_pattern_hits':hard_ai_hits,
      'context_review_required_categories':['transition_filler','generic_frame','evaluative_padding','abstract_nominalization'],
      'formal_reductio_marker_hits_retained':reductio,
      'max_nonformal_long_sentence_repeat':max_repeat,
      'top_nonformal_long_sentence_repetitions':top,
      'policy':'remove recurrent AI-like discourse framing while retaining formal proof markers citations anchors and claim content'
    }
    report.parent.mkdir(parents=True,exist_ok=True)
    report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(result,ensure_ascii=False))

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('docx',type=Path)
    ap.add_argument('--report',type=Path,default=Path('review/final-prose-variation-verification.json'))
    args=ap.parse_args()
    check(args.docx,args.report)
    if args.docx.name=='r2-reviewed.docx' and args.docx.parent.name=='final-book':
        from apply_obligation_thirteen import verify
        verify(args.docx)
