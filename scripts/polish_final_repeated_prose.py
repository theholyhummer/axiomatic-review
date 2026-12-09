#!/usr/bin/env python3
"""Post-process the assembled Word manuscript to reduce template-like prose repetition.

This pass changes explanatory wording only. It preserves paragraph ids, objection
heads, proof markers, citations, formulas, bookmarks, fields, sections, and all
non-document package parts.
"""
from __future__ import annotations

import argparse
import json
import re
from copy import copy
from pathlib import Path
from xml.etree import ElementTree as ET
from zipfile import ZipFile

from repair_chapter25_governing import MARKERS, answer_for, objection_claim
from apply_cross_scope_objection_refs import reference_base

DOC='word/document.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'

ROOT=Path(__file__).resolve().parents[1]
DATA=ROOT/'data/paragraphs.jsonl'

LEGACY_XSCOPE=re.compile(
    r"سبق هذا الاعتراض بعينه في (?P<scope>.+?) والجواب هناك جار هنا من الجهة نفسها؛ "
    r"ل(?:أن|ان) مادة الاعتراض والانتقال الذي يدفعها متطابقان\. "
)

def ptext(p):
    return ''.join((t.text or '') for t in p.iter(W+'t'))

def set_span_text(p,start,end,replacement):
    nodes=list(p.iter(W+'t'))
    full=''.join((n.text or '') for n in nodes)
    assert full[start:end],(start,end,full[:200])
    pos=0
    touched=[]
    for node in nodes:
        old=node.text or ''
        a,b=pos,pos+len(old)
        pos=b
        if b<=start or a>=end:
            continue
        touched.append((node,old,a,b))
    assert touched,(start,end)
    first=touched[0]
    last=touched[-1]
    if first is last:
        node,old,a,b=first
        node.text=old[:start-a]+replacement+old[end-a:]
        return
    node,old,a,b=first
    node.text=old[:start-a]+replacement
    for node,old,a,b in touched[1:-1]:
        node.text=''
    node,old,a,b=last
    node.text=old[end-a:]

def index_by_pid():
    out={}
    for line in DATA.read_text(encoding='utf-8').splitlines():
        if not line:
            continue
        row=json.loads(line)
        pid=row.get('para_id')
        idx=row.get('index')
        if pid and isinstance(idx,int):
            out[pid]=idx
    return out

def patch(src:Path,dst:Path,report:Path):
    by_pid=index_by_pid()
    with ZipFile(src) as zin:
        document=zin.read(DOC)
        root=ET.fromstring(document)
        before_math=[ET.tostring(x) for x in root.iter(M+'oMath')]
        before_bookmarks=[ET.tostring(x) for x in root.iter(W+'bookmarkStart')]
        before_fields=[ET.tostring(x) for x in root.iter(W+'fldChar')]
        before_sections=[ET.tostring(x) for x in root.iter(W+'sectPr')]

        changed_ch25=0
        changed_xscope=0
        heads_checked=0
        changed_ids=[]

        for p in root.iter(W+'p'):
            pid=p.get(W14+'paraId')
            if not pid:
                continue
            text=ptext(p)
            if not text:
                continue

            if text.startswith('اعتراض') and 'الجواب:' in text:
                marker_hit=next((k for k,m in MARKERS.items() if m in text),None)
                if marker_hit is not None and pid in by_pid:
                    start=text.index('الجواب:')
                    head=text[:start].strip()
                    claim=objection_claim(head)
                    new_answer=answer_for(marker_hit,claim,by_pid[pid])
                    old_head=head
                    set_span_text(p,start,len(text),new_answer)
                    after=ptext(p)
                    assert after[:after.index('الجواب:')].strip()==old_head,(pid,old_head,after[:160])
                    changed_ch25+=1
                    heads_checked+=1
                    changed_ids.append(pid)
                    text=after

            m=LEGACY_XSCOPE.search(text)
            if m:
                replacement=reference_base(m.group('scope'),pid)
                set_span_text(p,m.start(),m.end(),replacement)
                changed_xscope+=1
                changed_ids.append(pid)

        assert changed_ch25>=250,changed_ch25
        assert changed_xscope>=40,changed_xscope

        after_math=[ET.tostring(x) for x in root.iter(M+'oMath')]
        after_bookmarks=[ET.tostring(x) for x in root.iter(W+'bookmarkStart')]
        after_fields=[ET.tostring(x) for x in root.iter(W+'fldChar')]
        after_sections=[ET.tostring(x) for x in root.iter(W+'sectPr')]
        assert before_math==after_math
        assert before_bookmarks==after_bookmarks
        assert before_fields==after_fields
        assert before_sections==after_sections

        revised=ET.tostring(root,encoding='utf-8',xml_declaration=True)
        with ZipFile(dst,'w') as zout:
            zout.comment=zin.comment
            for member in zin.infolist():
                zout.writestr(copy(member),revised if member.filename==DOC else zin.read(member.filename))

    with ZipFile(dst) as z:
        assert z.testzip() is None
        root2=ET.fromstring(z.read(DOC))
        final='\n'.join(ptext(p) for p in root2.iter(W+'p'))
        assert 'الجواب: يفرض الاعتراض' not in final
        assert 'والجواب هناك جار هنا من الجهة نفسها؛ لأن مادة الاعتراض والانتقال الذي يدفعها متطابقان.' not in final
        assert 'هذا هو فرض الخلف لنقيض المطلوب' in final

    result={
      'status':'verified',
      'changed_chapter25_objection_answers':changed_ch25,
      'changed_cross_scope_reference_paragraphs':changed_xscope,
      'objection_heads_preserved':heads_checked,
      'paragraph_ids_touched':len(set(changed_ids)),
      'formal_reductio_marker_preserved':True,
      'math_preserved':True,
      'bookmarks_preserved':True,
      'fields_preserved':True,
      'sections_preserved':True,
      'policy':'lexical and syntactic variation only; proof claims references anchors and formal structure preserved'
    }
    report.parent.mkdir(parents=True,exist_ok=True)
    report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(result,ensure_ascii=False))

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('src',type=Path)
    ap.add_argument('dst',type=Path)
    ap.add_argument('--report',type=Path,required=True)
    args=ap.parse_args()
    patch(args.src,args.dst,args.report)
