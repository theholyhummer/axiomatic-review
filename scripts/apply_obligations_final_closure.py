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

def vals(xml,p): return [unescape(xml[a:b].decode('utf-8')) for a,b in p.runs]
def ptext(xml,p): return ''.join(vals(xml,p))

def patch(path=REVIEWED):
    path=Path(path)
    assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()==DIGEST
    data=json.loads(MANIFEST.read_text(encoding='utf-8'))
    records=data['records'];insertions=data['insertions']
    ids={r['para_id'] for r in records}
    assert len(ids)==len(records)
    ledger=json.loads(LEDGER.read_text(encoding='utf-8'))
    by={e['para_id']:deepcopy(e) for e in ledger}
    with ZipFile(SOURCE) as z: source=z.read(DOC)
    with ZipFile(path) as z: current=z.read(DOC)
    sp=source_paragraphs(source,ids);cp=source_paragraphs(current,ids)
    assert sp.keys()==ids and cp.keys()==ids
    ledger_view=apply_edits(source,ledger);lp=source_paragraphs(ledger_view,ids)
    root,prior=pars(current);changes=[];changed=[];audit=[]
    for r in records:
        pid=r['para_id'];target=r['new_text']
        assert r['locator']==f"document:{sp[pid].ordinal:05d}",(pid,r['locator'],sp[pid].ordinal)
        node=prior[pid]
        assert not list(node.iter(M+'oMath')),(pid,'target unexpectedly contains OMML')
        assert not list(node.iter(W+'fldChar')),(pid,'target unexpectedly contains field')
        cur=ptext(current,cp[pid]);expected=ptext(ledger_view,lp[pid])
        if cur!=target:
            assert equivalent(cur,expected),(pid,'current Word differs from approved ledger',cur,expected)
            cv=vals(current,cp[pid]);nz=[i for i,x in enumerate(cv) if x]
            assert nz,pid
            first=nz[0]
            for i,(a,b) in enumerate(cp[pid].runs):
                new=escape(target if i==first else '').encode('utf-8')
                if current[a:b]!=new:changes.append((a,b,new))
            changed.append(pid)
        sv=vals(source,sp[pid]);sn=[i for i,x in enumerate(sv) if x];assert sn,pid;first=sn[0]
        runs=[{'run':i+1,'old':x,'new':target if i==first else ''} for i,x in enumerate(sv)
              if x and x!=(target if i==first else '')]
        e=by.get(pid,{})
        e.update({'locator':r['locator'],'para_id':pid,'status':'approved','kind':'obligation_final_closure',
                  'runs':runs,
                  'evidence':list(dict.fromkeys([*(e.get('evidence') or []),
                    'review/obligations-final-closure.md',
                    'formal/ObligationsFinalClosure.lean#WaslFasl.ObligationsFinalClosure.'+r['theorem']])),
                  'inference_effect':'تقييد نتيجة الإلزام بتمام فروضه وإظهار الجسر المستقل ومنع التعميم غير المشتق',
                  'dependent_review':'review/obligations-final-closure.md',
                  'formatting_policy':'regular-proof-prose-v1'})
        by[pid]=e
        audit.append({'locator':r['locator'],'para_id':pid,'theorem':r['theorem'],'old':cur,'new':target})
    # Make implicit inline replies explicit in the two prose-heavy obligation blocks.
    # OMML-heavy Obligation 11 objections are deliberately left structurally untouched
    # and are governed by the authoritative correction inserted below.
    corpus=[]
    for line in (ROOT/'data/paragraphs.jsonl').open(encoding='utf-8'):
        o=json.loads(line)
        if o.get('part')!='word/document.xml' or not o.get('para_id'):continue
        idx=o.get('index',0);txt=(o.get('text') or '').strip()
        if 15431<=idx<=17653 and txt.startswith('اعتراض') and 'الجواب' not in txt and not o.get('math'):
            corpus.append(o['para_id'])
    assert len(corpus)==65,('implicit reply count changed',len(corpus))
    # Re-read positions after the conclusion edits are planned; all source ids stay stable.
    extra_sp=source_paragraphs(source,set(corpus));extra_cp=source_paragraphs(current,set(corpus))
    extra_lp=source_paragraphs(ledger_view,set(corpus))
    import re
    for pid in corpus:
        cur=ptext(current,extra_cp[pid]);expected=ptext(ledger_view,extra_lp[pid])
        if 'الجواب' in cur:continue
        m=re.match(r'^(اعتراض\\s+[^:]+:\\s*[^:]+):\\s*(.+)
        if ins['para_id'] in prior:
            assert plain(prior[ins['para_id']])==ins['text']
            continue
        assert ins['before'] in prior
        loc=source_paragraphs(current,{ins['before']})[ins['before']]
        changes.append((loc.start,loc.start,paragraph(ins['para_id'],ins['text'])))
        audit.append({'insert_before':ins['before'],'para_id':ins['para_id'],'new':ins['text']})
    new=splice(current,changes);rr,ps=pars(new)
    assert all(plain(ps[r['para_id']])==r['new_text'] for r in records)
    assert all(plain(ps[i['para_id']])==i['text'] for i in insertions)
    unchanged=set(prior)-set(changed)
    assert all(ET.tostring(prior[k])==ET.tostring(ps[k]) for k in unchanged)
    for tag in (M+'oMath',W+'bookmarkStart',W+'bookmarkEnd',W+'sectPr',W+'fldChar',W+'instrText'):
        assert [ET.tostring(x) for x in root.iter(tag)]==[ET.tostring(x) for x in rr.iter(tag)],tag
    out=[];seen=set()
    for e in ledger:
        pid=e['para_id'];out.append(by[pid]);seen.add(pid)
    for pid in ids-seen:out.append(by[pid])
    if changes:
        tmp=path.with_suffix('.obligations-final.tmp')
        with ZipFile(path) as zin,ZipFile(tmp,'w') as zout:
            zout.comment=zin.comment
            for item in zin.infolist():
                zout.writestr(copy(item),new if item.filename==DOC else zin.read(item.filename))
        with ZipFile(path) as a,ZipFile(tmp) as b:
            assert b.testzip() is None and a.namelist()==b.namelist()
            assert all(a.read(k)==b.read(k) for k in a.namelist() if k!=DOC)
        tmp.replace(path)
    LEDGER.write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    report={'records':len(records),'explicit_reply_labels':len(corpus),'insertions':len(insertions),'changed':len(changed),'audit':audit}
    REPORT.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print('Verified final obligation closure:',len(records),'source conclusions;',len(corpus),'explicit reply labels;',len(insertions),'authoritative correction;',len(changed),'source paragraphs changed.')
    print('Preserved OMML, fields, bookmarks, sections and every unrelated paragraph.')

if __name__=='__main__':
    patch()
,cur,flags=re.S)
        assert m,(pid,cur[:180])
        target=m.group(1)+'. الجواب: '+m.group(2)
        assert equivalent(cur,expected),(pid,'current Word differs from approved ledger')
        cv=vals(current,extra_cp[pid]);nz=[i for i,x in enumerate(cv) if x];assert nz,pid;first=nz[0]
        for i,(a,b) in enumerate(extra_cp[pid].runs):
            new=escape(target if i==first else '').encode('utf-8')
            if current[a:b]!=new:changes.append((a,b,new))
        changed.append(pid)
        sv=vals(source,extra_sp[pid]);sn=[i for i,x in enumerate(sv) if x];assert sn,pid;first=sn[0]
        runs=[{'run':i+1,'old':x,'new':target if i==first else ''} for i,x in enumerate(sv)
              if x and x!=(target if i==first else '')]
        e=by.get(pid,{})
        e.update({'locator':f"document:{extra_sp[pid].ordinal:05d}",'para_id':pid,'status':'approved',
                  'kind':'obligation_explicit_reply_label','runs':runs,
                  'evidence':list(dict.fromkeys([*(e.get('evidence') or []),'review/obligations-final-closure.md'])),
                  'inference_effect':'اظهار حد الاعتراض والجواب من غير تغيير مادة الرد',
                  'dependent_review':'review/obligations-final-closure.md','formatting_policy':'regular-proof-prose-v1'})
        by[pid]=e
        ids.add(pid)
        audit.append({'locator':f"document:{extra_sp[pid].ordinal:05d}",'para_id':pid,'kind':'explicit_reply_label','new':target})

    # Add one authoritative correction after the OMML-heavy Obligation 11 proof.
    for ins in insertions:
        if ins['para_id'] in prior:
            assert plain(prior[ins['para_id']])==ins['text']
            continue
        assert ins['before'] in prior
        loc=source_paragraphs(current,{ins['before']})[ins['before']]
        changes.append((loc.start,loc.start,paragraph(ins['para_id'],ins['text'])))
        audit.append({'insert_before':ins['before'],'para_id':ins['para_id'],'new':ins['text']})
    new=splice(current,changes);rr,ps=pars(new)
    assert all(plain(ps[r['para_id']])==r['new_text'] for r in records)
    assert all(plain(ps[i['para_id']])==i['text'] for i in insertions)
    unchanged=set(prior)-set(changed)
    assert all(ET.tostring(prior[k])==ET.tostring(ps[k]) for k in unchanged)
    for tag in (M+'oMath',W+'bookmarkStart',W+'bookmarkEnd',W+'sectPr',W+'fldChar',W+'instrText'):
        assert [ET.tostring(x) for x in root.iter(tag)]==[ET.tostring(x) for x in rr.iter(tag)],tag
    out=[];seen=set()
    for e in ledger:
        pid=e['para_id'];out.append(by[pid]);seen.add(pid)
    for pid in ids-seen:out.append(by[pid])
    if changes:
        tmp=path.with_suffix('.obligations-final.tmp')
        with ZipFile(path) as zin,ZipFile(tmp,'w') as zout:
            zout.comment=zin.comment
            for item in zin.infolist():
                zout.writestr(copy(item),new if item.filename==DOC else zin.read(item.filename))
        with ZipFile(path) as a,ZipFile(tmp) as b:
            assert b.testzip() is None and a.namelist()==b.namelist()
            assert all(a.read(k)==b.read(k) for k in a.namelist() if k!=DOC)
        tmp.replace(path)
    LEDGER.write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    report={'records':len(records),'insertions':len(insertions),'changed':len(changed),'audit':audit}
    REPORT.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print('Verified final obligation closure:',len(records),'source conclusions;',len(insertions),'authoritative correction;',len(changed),'source paragraphs changed.')
    print('Preserved OMML, fields, bookmarks, sections and every unrelated paragraph.')

if __name__=='__main__':
    patch()
