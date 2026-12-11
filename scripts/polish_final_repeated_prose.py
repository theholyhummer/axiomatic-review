#!/usr/bin/env python3
"""Post-process the assembled Word manuscript to reduce template-like prose repetition.

This pass changes explanatory wording only. It preserves paragraph ids, objection
heads, proof markers, citations, formulas, bookmarks, fields, sections, and every
byte outside the touched Word text nodes.
"""
from __future__ import annotations

import argparse
import json
import re
from copy import copy
from pathlib import Path
from xml.etree import ElementTree as ET
from xml.sax.saxutils import escape, unescape
from zipfile import ZipFile

from apply_verified_edits import source_paragraphs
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

DETAIL_PREFIXES={
    'ويتعلق خصوص الوصل':'يتعلق خصوص الوصل',
    'ويتبدل هنا موضع التنزيل إلى الوصل':'يتبدل موضع التنزيل إلى الوصل',
    'ويتبدل هنا موضع التنزيل الى الوصل':'يتبدل موضع التنزيل الى الوصل',
    'ويتبدل هنا موضوع التطبيق إلى شرط الإمكان الترنسندنتالي':'يتبدل موضوع التطبيق إلى شرط الإمكان الترنسندنتالي',
    'ويتبدل هنا موضوع التطبيق الى شرط الامكان الترنسندنتالي':'يتبدل موضوع التطبيق الى شرط الامكان الترنسندنتالي',
}

def ptext_node(p):
    return ''.join((t.text or '') for t in p.iter(W+'t'))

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

def source_text_by_pid():
    out={}
    for line in DATA.read_text(encoding='utf-8').splitlines():
        if not line:
            continue
        row=json.loads(line)
        pid=row.get('para_id')
        if pid:
            out[pid]=(row.get('text') or '').strip()
    return out

def span_changes(xml,p,start,end,replacement):
    values=[unescape(xml[a:b].decode('utf-8')) for a,b in p.runs]
    full=''.join(values)
    assert 0<=start<end<=len(full),(p.para_id,start,end,len(full))
    touched=[]
    pos=0
    for i,((a,b),old) in enumerate(zip(p.runs,values)):
        lo,hi=pos,pos+len(old)
        pos=hi
        if hi<=start or lo>=end:
            continue
        touched.append((i,a,b,old,lo,hi))
    assert touched,(p.para_id,start,end,full[:200])
    changes=[]
    first=touched[0]
    last=touched[-1]
    if first[0]==last[0]:
        _,a,b,old,lo,hi=first
        new=old[:start-lo]+replacement+old[end-lo:]
        changes.append((a,b,escape(new).encode('utf-8')))
        return changes
    _,a,b,old,lo,hi=first
    changes.append((a,b,escape(old[:start-lo]+replacement).encode('utf-8')))
    for _,a,b,old,lo,hi in touched[1:-1]:
        changes.append((a,b,b''))
    _,a,b,old,lo,hi=last
    changes.append((a,b,escape(old[end-lo:]).encode('utf-8')))
    return changes

def splice(xml,changes):
    pieces=[]
    end=0
    for a,b,new in sorted(changes):
        assert a>=end,(a,end)
        pieces.extend((xml[end:a],new))
        end=b
    pieces.append(xml[end:])
    return b''.join(pieces)

def multi_span_changes(xml,p,replacements):
    values=[unescape(xml[a:b].decode('utf-8')) for a,b in p.runs]
    full=''.join(values)
    reps=sorted(replacements,key=lambda x:x[0])
    last=-1
    for start,end,replacement in reps:
        assert 0<=start<=end<=len(full),(p.para_id,start,end,len(full))
        assert start>=last,(p.para_id,start,last)
        last=end
    changes=[]
    pos=0
    for (a,b),old in zip(p.runs,values):
        lo,hi=pos,pos+len(old)
        pos=hi
        cursor=lo
        out=[]
        for start,end,replacement in reps:
            if end<=lo or start>=hi:
                continue
            if start<lo:
                cursor=max(cursor,min(hi,end))
                continue
            if cursor<start:
                out.append(full[cursor:start])
            out.append(replacement)
            cursor=max(cursor,min(hi,end))
        if cursor<hi:
            out.append(full[cursor:hi])
        new=''.join(out)
        if new!=old:
            changes.append((a,b,escape(new).encode('utf-8')))
    return changes

def structural_signature(xml):
    root=ET.fromstring(xml)
    return {
      'math':[ET.tostring(x) for x in root.iter(M+'oMath')],
      'bookmark_start':[ET.tostring(x) for x in root.iter(W+'bookmarkStart')],
      'bookmark_end':[ET.tostring(x) for x in root.iter(W+'bookmarkEnd')],
      'fields':[ET.tostring(x) for x in root.iter(W+'fldChar')],
      'instr':[ET.tostring(x) for x in root.iter(W+'instrText')],
      'sections':[ET.tostring(x) for x in root.iter(W+'sectPr')],
    }

def patch(src:Path,dst:Path,report:Path):
    by_pid=index_by_pid()
    original_text=source_text_by_pid()
    with ZipFile(src) as zin:
        document=zin.read(DOC)
        root=ET.fromstring(document)
        before_sig=structural_signature(document)
        plans={}

        pending_claim=None
        for p in root.iter(W+'p'):
            pid=p.get(W14+'paraId')
            if not pid:
                continue
            text=ptext_node(p)
            if not text:
                continue

            claim=None
            if text.startswith('اعتراض'):
                head=text.split('الجواب:',1)[0].strip()
                pending_claim=objection_claim(head)
                if 'الجواب:' in text:
                    start=text.index('الجواب:')
                    claim=pending_claim
                    pending_claim=None
                    marker_hit=next((k for k,m in MARKERS.items() if m in text),None)
                    if marker_hit is not None and pid in by_pid:
                        new_answer=answer_for(marker_hit,claim,by_pid[pid],original_text.get(pid,''))
                        plans.setdefault(pid,[]).append((start,len(text),new_answer,'chapter25',head))
                        continue
            elif text.startswith('الجواب'):
                claim=pending_claim
                pending_claim=None
            else:
                pending_claim=None

            m=LEGACY_XSCOPE.search(text)
            if m:
                plans.setdefault(pid,[]).append(
                    (m.start(),m.end(),reference_base(m.group('scope'),pid,claim),'cross_scope',None)
                )
            elif claim:
                old='سبق هذا الاعتراض بعينه في'
                at=text.find(old)
                if at>=0:
                    plans.setdefault(pid,[]).append((at,at+len(old),f'سبق اعتراض {claim} بعينه في','cross_scope_claim',None))

            if claim:
                for old,new in DETAIL_PREFIXES.items():
                    at=text.find(old)
                    if at>=0:
                        plans.setdefault(pid,[]).append((at,at+len(old),f'وفي دعوى {claim} {new}','cross_scope_detail',None))
                        break

        chapter25=sum(kind=='chapter25' for xs in plans.values() for *_,kind,_ in xs)
        xscope=sum(kind in ('cross_scope','cross_scope_claim','cross_scope_detail') for xs in plans.values() for *_,kind,_ in xs)
        assert chapter25==0 or chapter25>=250,chapter25
        assert xscope==0 or xscope>=40,xscope

        positions=source_paragraphs(document,set(plans))
        assert set(positions)==set(plans)
        changes=[]
        for pid,xs in plans.items():
            p=positions[pid]
            current=''.join(unescape(document[a:b].decode('utf-8')) for a,b in p.runs)
            logical=[]
            for start,end,replacement,kind,head in sorted(xs,key=lambda x:x[0]):
                if kind=='chapter25':
                    assert current[:start].strip()==head,(pid,current[:start],head)
                logical.append((start,end,replacement))
            changes.extend(multi_span_changes(document,p,logical))

        revised=splice(document,changes)
        after_sig=structural_signature(revised)
        assert before_sig==after_sig

        with ZipFile(dst,'w') as zout:
            zout.comment=zin.comment
            for member in zin.infolist():
                zout.writestr(copy(member),revised if member.filename==DOC else zin.read(member.filename))

    with ZipFile(src) as a,ZipFile(dst) as b:
        assert b.testzip() is None
        assert a.namelist()==b.namelist()
        for name in a.namelist():
            if name!=DOC:
                assert a.read(name)==b.read(name),name
        final=ET.fromstring(b.read(DOC))
        final_text='\n'.join(ptext_node(p) for p in final.iter(W+'p'))
        assert 'الجواب: يفرض الاعتراض' not in final_text
        assert 'والجواب هناك جار هنا من الجهة نفسها؛ لأن مادة الاعتراض والانتقال الذي يدفعها متطابقان.' not in final_text
        assert 'هذا هو فرض الخلف لنقيض المطلوب' in final_text

    result={
      'status':'verified',
      'changed_chapter25_objection_answers':chapter25,
      'changed_cross_scope_reference_paragraphs':xscope,
      'paragraph_ids_touched':len(plans),
      'formal_reductio_marker_preserved':True,
      'math_preserved':True,
      'bookmarks_preserved':True,
      'fields_preserved':True,
      'sections_preserved':True,
      'all_non_document_package_parts_byte_preserved':True,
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
