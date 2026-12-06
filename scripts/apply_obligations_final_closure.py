#!/usr/bin/env python3
from pathlib import Path
from zipfile import ZipFile
from copy import copy, deepcopy
from xml.etree import ElementTree as ET
from xml.sax.saxutils import escape, unescape
import hashlib, json

from apply_verified_edits import source_paragraphs, apply_edits
from apply_explanatory_sections import pars, plain, splice, paragraph, DOC, W
from polish_preliminary_prose import equivalent

ROOT=Path(__file__).resolve().parents[1]
SOURCE=ROOT/'source/r2.docx'
REVIEWED=ROOT/'edits/r2-reviewed.docx'
LEDGER=ROOT/'edits/approved.json'
MANIFEST=ROOT/'review/obligations-final-closure.json'
REPORT=ROOT/'review/obligations-final-closure-verification.json'
DIGEST='326899c9f7ae7e29626873a8daceaca2f9f4600cb5141f373e23a992204ffd02'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'

def vals(xml,p):
    return [unescape(xml[a:b].decode('utf-8')) for a,b in p.runs]

def ptext(xml,p):
    return ''.join(vals(xml,p))

def schedule_text_change(current,position,target,changes):
    values=vals(current,position)
    nonempty=[i for i,x in enumerate(values) if x]
    assert nonempty
    first=nonempty[0]
    for i,(a,b) in enumerate(position.runs):
        replacement=escape(target if i==first else '').encode('utf-8')
        if current[a:b]!=replacement:
            changes.append((a,b,replacement))

def ledger_runs(source,position,target):
    values=vals(source,position)
    nonempty=[i for i,x in enumerate(values) if x]
    assert nonempty
    first=nonempty[0]
    return [
        {'run':i+1,'old':x,'new':target if i==first else ''}
        for i,x in enumerate(values)
        if x and x!=(target if i==first else '')
    ]

def patch(path=REVIEWED):
    path=Path(path)
    assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()==DIGEST
    data=json.loads(MANIFEST.read_text(encoding='utf-8'))
    records=data['records']
    insertions=data['insertions']
    conclusion_ids={r['para_id'] for r in records}
    assert len(conclusion_ids)==len(records)

    ledger=json.loads(LEDGER.read_text(encoding='utf-8'))
    ledger_by={e['para_id']:deepcopy(e) for e in ledger}

    with ZipFile(SOURCE) as z:
        source=z.read(DOC)
    with ZipFile(path) as z:
        current=z.read(DOC)

    source_positions=source_paragraphs(source,conclusion_ids)
    current_positions=source_paragraphs(current,conclusion_ids)
    assert source_positions.keys()==conclusion_ids
    assert current_positions.keys()==conclusion_ids

    ledger_view=apply_edits(source,ledger)
    ledger_positions=source_paragraphs(ledger_view,conclusion_ids)
    root,prior=pars(current)
    changes=[]
    changed=[]
    audit=[]

    for record in records:
        pid=record['para_id']
        target=record['new_text']
        source_pos=source_positions[pid]
        current_pos=current_positions[pid]
        assert record['locator']==f"document:{source_pos.ordinal:05d}",(pid,record['locator'],source_pos.ordinal)

        node=prior[pid]
        assert not list(node.iter(M+'oMath')),(pid,'target unexpectedly contains OMML')
        assert not list(node.iter(W+'fldChar')),(pid,'target unexpectedly contains field')

        current_text=ptext(current,current_pos)
        expected=ptext(ledger_view,ledger_positions[pid])
        if current_text!=target:
            assert equivalent(current_text,expected),(pid,'current Word differs from approved ledger')
            schedule_text_change(current,current_pos,target,changes)
            changed.append(pid)

        entry=ledger_by.get(pid,{})
        entry.update({
            'locator':record['locator'],
            'para_id':pid,
            'status':'approved',
            'kind':'obligation_final_closure',
            'runs':ledger_runs(source,source_pos,target),
            'evidence':list(dict.fromkeys([
                *(entry.get('evidence') or []),
                'review/obligations-final-closure.md',
                'formal/ObligationsFinalClosure.lean#WaslFasl.ObligationsFinalClosure.'+record['theorem']
            ])),
            'inference_effect':'تقييد نتيجة الإلزام بتمام فروضه وإظهار الجسر المستقل ومنع التعميم غير المشتق',
            'dependent_review':'review/obligations-final-closure.md',
            'formatting_policy':'regular-proof-prose-v1'
        })
        ledger_by[pid]=entry
        audit.append({
            'locator':record['locator'],
            'para_id':pid,
            'theorem':record['theorem'],
            'old':current_text,
            'new':target
        })

    # In two prose-heavy obligation blocks, the authored response already
    # follows the second colon but lacks the literal response label.
    implicit=[]
    for line in (ROOT/'data/paragraphs.jsonl').open(encoding='utf-8'):
        obj=json.loads(line)
        if obj.get('part')!='word/document.xml' or not obj.get('para_id'):
            continue
        index=obj.get('index',0)
        authored=(obj.get('text') or '').strip()
        if 15431<=index<=17653 and authored.startswith('اعتراض') and 'الجواب' not in authored and not obj.get('math'):
            implicit.append(obj['para_id'])
    assert len(implicit)==65,('implicit reply count changed',len(implicit))

    implicit_ids=set(implicit)
    implicit_source=source_paragraphs(source,implicit_ids)
    implicit_current=source_paragraphs(current,implicit_ids)
    implicit_ledger=source_paragraphs(ledger_view,implicit_ids)

    for pid in implicit:
        current_text=ptext(current,implicit_current[pid])
        if 'الجواب' in current_text:
            continue
        expected=ptext(ledger_view,implicit_ledger[pid])
        assert equivalent(current_text,expected),(pid,'current Word differs from approved ledger')
        parts=current_text.split(':',2)
        assert len(parts)==3,(pid,current_text[:220])
        objection_label=parts[0].strip()
        objection_body=parts[1].strip()
        response=parts[2].strip()
        assert objection_label.startswith('اعتراض') and objection_body and response,(pid,current_text[:220])
        target=f'{objection_label}: {objection_body}. الجواب: {response}'
        schedule_text_change(current,implicit_current[pid],target,changes)
        changed.append(pid)

        source_pos=implicit_source[pid]
        entry=ledger_by.get(pid,{})
        entry.update({
            'locator':f"document:{source_pos.ordinal:05d}",
            'para_id':pid,
            'status':'approved',
            'kind':'obligation_explicit_reply_label',
            'runs':ledger_runs(source,source_pos,target),
            'evidence':list(dict.fromkeys([
                *(entry.get('evidence') or []),
                'review/obligations-final-closure.md'
            ])),
            'inference_effect':'اظهار حد الاعتراض والجواب من غير تغيير مادة الرد',
            'dependent_review':'review/obligations-final-closure.md',
            'formatting_policy':'regular-proof-prose-v1'
        })
        ledger_by[pid]=entry
        audit.append({
            'locator':f"document:{source_pos.ordinal:05d}",
            'para_id':pid,
            'kind':'explicit_reply_label',
            'new':target
        })

    # The OMML-heavy Obligation 11 text is preserved byte-for-byte. An
    # authoritative prose correction is inserted immediately before Obligation 12.
    for insertion in insertions:
        if insertion['para_id'] in prior:
            assert plain(prior[insertion['para_id']])==insertion['text']
            continue
        assert insertion['before'] in prior
        before_pos=source_paragraphs(current,{insertion['before']})[insertion['before']]
        changes.append((before_pos.start,before_pos.start,paragraph(insertion['para_id'],insertion['text'])))
        audit.append({
            'insert_before':insertion['before'],
            'para_id':insertion['para_id'],
            'new':insertion['text']
        })

    new=splice(current,changes)
    revised_root,revised=pars(new)

    assert all(plain(revised[r['para_id']])==r['new_text'] for r in records)
    assert all(plain(revised[i['para_id']])==i['text'] for i in insertions)

    for pid in implicit:
        assert 'الجواب' in plain(revised[pid]),pid

    unchanged=set(prior)-set(changed)
    assert all(ET.tostring(prior[k])==ET.tostring(revised[k]) for k in unchanged)

    for tag in (M+'oMath',W+'bookmarkStart',W+'bookmarkEnd',W+'sectPr',W+'fldChar',W+'instrText'):
        assert [ET.tostring(x) for x in root.iter(tag)]==[ET.tostring(x) for x in revised_root.iter(tag)],tag

    all_source_ids=conclusion_ids|implicit_ids
    output=[]
    seen=set()
    for entry in ledger:
        pid=entry['para_id']
        output.append(ledger_by[pid])
        seen.add(pid)
    for pid in all_source_ids-seen:
        output.append(ledger_by[pid])

    if changes:
        tmp=path.with_suffix('.obligations-final.tmp')
        with ZipFile(path) as zin,ZipFile(tmp,'w') as zout:
            zout.comment=zin.comment
            for item in zin.infolist():
                zout.writestr(copy(item),new if item.filename==DOC else zin.read(item.filename))
        with ZipFile(path) as before,ZipFile(tmp) as after:
            assert after.testzip() is None
            assert before.namelist()==after.namelist()
            assert all(before.read(name)==after.read(name) for name in before.namelist() if name!=DOC)
        tmp.replace(path)

    LEDGER.write_text(json.dumps(output,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    report={
        'records':len(records),
        'explicit_reply_labels':len(implicit),
        'insertions':len(insertions),
        'changed':len(changed),
        'audit':audit
    }
    REPORT.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print('Verified final obligation closure:',len(records),'source conclusions;',
          len(implicit),'explicit reply labels;',len(insertions),'authoritative correction;',
          len(changed),'source paragraphs changed.')
    print('Preserved OMML, fields, bookmarks, sections and every unrelated paragraph.')

if __name__=='__main__':
    patch()
