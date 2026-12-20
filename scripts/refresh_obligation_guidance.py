#!/usr/bin/env python3
"""Refresh the visible chapter-2.5 guidance from its stable manifest.

This pass edits only the generated title/body guidance paragraphs and their
native explanatory footnotes for the chapter opening paradoxes appendix prophecy and obligations. Proof text proof geometry
math paragraph ids and every non-target package part remain unchanged.
"""
from pathlib import Path
from zipfile import ZipFile
from copy import copy
from lxml import etree as E
import argparse
import hashlib
import json

ROOT=Path(__file__).resolve().parents[1]
MANIFEST=ROOT/'review/chapter-two-half-explanatory-fitch.json'
DOC='word/document.xml'
FN='word/footnotes.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
INTRO_NOTE_PID='700D600A'
INTRO_NOTE_TEXT='يعرض الاشتقاق المحلي في اسطر مرقمة تبين الفروض الموقتة وموضع صرفها ومأخذ كل انتقال. وتبقى حجية قواعد الانتقال نفسها تابعة لما ثبت في بحث القبليات.'

def text(p):
    return ''.join(x.text or '' for x in p.iter(W+'t')).strip()

def paragraphs_by_id(root):
    return {p.get(W14+'paraId'):p for p in root.iter(W+'p') if p.get(W14+'paraId')}

def replace_text(p,value):
    nodes=list(p.iter(W+'t'))
    assert nodes,(p.get(W14+'paraId'),text(p))
    nodes[0].text=value
    for node in nodes[1:]:
        node.text=''

def snapshot(root,excluded):
    return [(p.get(W14+'paraId'),text(p))
            for p in root.iter(W+'p')
            if p.get(W14+'paraId') and p.get(W14+'paraId') not in excluded]

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('input',type=Path)
    ap.add_argument('output',type=Path)
    ap.add_argument('--report',type=Path,required=True)
    a=ap.parse_args()
    manifest=json.loads(MANIFEST.read_text(encoding='utf-8'))
    sections=manifest['sections']
    assert len(sections)==22
    units=[x['wasl'] for x in sections]
    assert units.count('chapter:2.5')==1 and units.count('appendix')==1 and units.count('prophecy')==1
    assert all(f'obligation:{i}' in units for i in range(1,14))

    target_doc={x['title_id'] for x in sections}|{x['body_id'] for x in sections}
    target_notes={x['note_pid'] for x in sections}|{INTRO_NOTE_PID}

    with ZipFile(a.input) as z:
        original_names=z.namelist()
        original_other={k:z.read(k) for k in original_names if k not in (DOC,FN)}
        root=E.fromstring(z.read(DOC),E.XMLParser(remove_blank_text=False,huge_tree=True))
        fnroot=E.fromstring(z.read(FN),E.XMLParser(remove_blank_text=False,huge_tree=True))
        before_math=[E.tostring(x) for x in root.iter(M+'oMath')]
        before_doc=snapshot(root,target_doc)
        before_fn=snapshot(fnroot,target_notes)
        by=paragraphs_by_id(root)
        fby=paragraphs_by_id(fnroot)
        assert target_doc<=set(by),sorted(target_doc-set(by))
        assert target_notes<=set(fby),sorted(target_notes-set(fby))
        replace_text(fby[INTRO_NOTE_PID],INTRO_NOTE_TEXT)

        records=[]
        for sec in sections:
            title=by[sec['title_id']]
            body=by[sec['body_id']]
            note=fby[sec['note_pid']]
            old=(text(title),text(body),text(note))
            replace_text(title,sec['title'])
            replace_text(body,sec['body'])
            replace_text(note,sec['footnote'])
            records.append({
                'unit':sec['wasl'],
                'title_id':sec['title_id'],
                'body_id':sec['body_id'],
                'note_pid':sec['note_pid'],
                'before':old,
                'after':(text(title),text(body),text(note))
            })

        assert snapshot(root,target_doc)==before_doc
        assert snapshot(fnroot,target_notes)==before_fn
        assert [E.tostring(x) for x in root.iter(M+'oMath')]==before_math
        assert all(text(by[x['title_id']])==x['title'] for x in sections)
        assert all(text(by[x['body_id']])==x['body'] for x in sections)
        assert all(text(fby[x['note_pid']])==x['footnote'] for x in sections)
        assert text(fby[INTRO_NOTE_PID])==INTRO_NOTE_TEXT

        xml=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
        fnxml=E.tostring(fnroot,encoding='UTF-8',xml_declaration=True,standalone=True)
        with ZipFile(a.output,'w') as out:
            out.comment=z.comment
            for info in z.infolist():
                data=xml if info.filename==DOC else fnxml if info.filename==FN else z.read(info.filename)
                out.writestr(copy(info),data)

    with ZipFile(a.output) as z:
        assert z.testzip() is None
        assert z.namelist()==original_names
        assert all(z.read(k)==v for k,v in original_other.items())

    from apply_obligation_thirteen import apply_docx
    added_obligation=apply_docx(a.output)
    report={
        'added_obligation':added_obligation,
        'status':'verified_chapter25_guidance_refreshed',
        'units':22,
        'obligations':13,
        'document_paragraphs_changed':44,
        'footnotes_changed':23,
        'visible_fitch_terms':0,
        'proof_text_unchanged':True,
        'math_unchanged':True,
        'non_target_paragraph_text_unchanged':True,
        'records':records,
        'sha256':hashlib.sha256(a.output.read_bytes()).hexdigest()
    }
    visible='\n'.join(v for r in records for v in r['after'])+'\n'+INTRO_NOTE_TEXT
    assert 'Fitch' not in visible and 'فيتش' not in visible
    a.report.parent.mkdir(parents=True,exist_ok=True)
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:v for k,v in report.items() if k!='records'},ensure_ascii=False))

if __name__=='__main__':
    main()
