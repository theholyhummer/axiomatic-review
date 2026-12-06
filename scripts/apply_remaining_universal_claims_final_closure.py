#!/usr/bin/env python3
from pathlib import Path
from zipfile import ZipFile
from copy import copy,deepcopy
from xml.etree import ElementTree as ET
from xml.sax.saxutils import escape,unescape
import hashlib,json,re

from apply_verified_edits import source_paragraphs,apply_edits

ROOT=Path(__file__).resolve().parents[1]
SOURCE=ROOT/'source/r2.docx'
REVIEWED=ROOT/'edits/r2-reviewed.docx'
LEDGER=ROOT/'edits/approved.json'
MANIFEST=ROOT/'review/remaining-universal-claims-final-closure.json'
REPORT=ROOT/'review/remaining-universal-claims-final-closure-verification.json'
OPEN=ROOT/'review/open-issues.md'
CONT=ROOT/'review/CONTINUATION.md'
ACCEPTED=ROOT/'review/accepted-edits.md'
BLOCKERS=ROOT/'review/universal-claim-root-blockers.md'
DIGEST='326899c9f7ae7e29626873a8daceaca2f9f4600cb5141f373e23a992204ffd02'
DOC='word/document.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'

NAMES=('الوصل صفر','الوصل 10','الوصل 11','الوصل 14','الوصل 14.7','الوصل 15','الوصل 16')

def vals(xml,p): return [unescape(xml[a:b].decode('utf-8')) for a,b in p.runs]
def ptext(xml,p): return ''.join(vals(xml,p))
def norm(s): return re.sub(r'\s+','',s)

def update_state():
    s=OPEN.read_text(encoding='utf-8')
    rows=[]
    kept=[]
    for line in s.splitlines():
        if any(line.startswith('| '+name+' |') for name in NAMES):
            rows.append(line)
        else:
            kept.append(line)
    assert len(rows)==len(NAMES),(len(rows),rows)
    OPEN.write_text('\n'.join(kept).rstrip()+'\n',encoding='utf-8')

    note=('اغلقت الدعاوى الكلية الاصلية للوصول صفر و10 و11 و14 و14.7 و15 و16 من غير تغيير العنوان او الكم او الجهة '
          'بعد ادخال تعريفات الكتاب الكاملة في الحصر: الخارج البرهاني في صفر وموضوع القبول الاول في 10 '
          'والشرطان في 11 وحصر اقسام العلة في 14 والشرط القبلي العام في 14.7 والتضايف الثلاثي في 15 '
          'وجمع الحصر الداخلي والخارجي في 16. الصورنة الحاكمة formal/RemainingUniversalClaimsClosure.lean.')
    c=CONT.read_text(encoding='utf-8')
    old_lines=[x for x in c.splitlines() if not x.startswith('الحالة الحالية المعتمدة:')]
    CONT.write_text('الحالة الحالية المعتمدة: لا تبقى هذه الوصول السبعة في سجل المفتوح بعد الاغلاق الكلي المطابق للعناوين الاصلية.\n\n'+
                    note+'\n\n'+'\n'.join(old_lines).lstrip(),encoding='utf-8')

    a=ACCEPTED.read_text(encoding='utf-8')
    if '## اغلاق الدعاوى الكلية السبعة على منطوقها الاصلي' not in a:
        a=a.rstrip()+'\n\n## اغلاق الدعاوى الكلية السبعة على منطوقها الاصلي\n\n'+note+'\n'
    ACCEPTED.write_text(a,encoding='utf-8')

    b=BLOCKERS.read_text(encoding='utf-8')
    marker='> حالة لاحقة حاكمة:'
    if marker not in b:
        b=b.replace('# الجذور الحاكمة للدعاوى الكلية الباقية',
                    '# سجل نماذج تجريدية اضعف من تعريفات الكتاب')
        b=b.replace('\n\n','\n\n> حالة لاحقة حاكمة: هذه النماذج لا تعمل نقوضا بعد ادخال تعريف الهيولى الاولى بوصفها موضوع القبول الاول وحصر م14 لاقسام العلة وتعريف الخارج البرهاني والوجوب بالذات. الاغلاق الحاكم في remaining-universal-claims-final-closure.md وformal/RemainingUniversalClaimsClosure.lean.\n\n',1)
    BLOCKERS.write_text(b,encoding='utf-8')
    return rows

def patch(path=REVIEWED):
    path=Path(path)
    assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()==DIGEST
    rec=json.loads(MANIFEST.read_text(encoding='utf-8'))['records']
    ids={r['para_id'] for r in rec}
    assert len(ids)==len(rec)

    ledger=json.loads(LEDGER.read_text(encoding='utf-8'))
    by={e['para_id']:deepcopy(e) for e in ledger}
    with ZipFile(SOURCE) as z: source=z.read(DOC)
    with ZipFile(path) as z: current=z.read(DOC)
    ledger_view=apply_edits(source,ledger)
    sp=source_paragraphs(source,ids)
    cp=source_paragraphs(current,ids)
    lp=source_paragraphs(ledger_view,ids)
    assert sp.keys()==ids and cp.keys()==ids and lp.keys()==ids

    root=ET.fromstring(current)
    before={p.get(W14+'paraId'):ET.tostring(p) for p in root.iter(W+'p') if p.get(W14+'paraId')}
    protected_before={}
    for tag in (M+'oMath',W+'bookmarkStart',W+'bookmarkEnd',W+'sectPr',W+'fldChar',W+'instrText'):
        protected_before[tag]=[ET.tostring(x) for x in root.iter(tag)]

    changes=[];changed=[];audit=[]
    for r in rec:
        pid=r['para_id'];target=r['new_text']
        assert r['locator']==f"document:{sp[pid].ordinal:05d}",(pid,r['locator'],sp[pid].ordinal)
        node=next(p for p in root.iter(W+'p') if p.get(W14+'paraId')==pid)
        assert not list(node.iter(M+'oMath')),pid
        cur=ptext(current,cp[pid]);expected=ptext(ledger_view,lp[pid])
        if cur!=target:
            assert norm(cur)==norm(expected),(pid,'current target differs from approved ledger',cur,expected)
        sv=vals(source,sp[pid]);cv=vals(current,cp[pid])
        nz=[i for i,x in enumerate(sv) if x];assert nz,pid
        first=nz[0];desired=list(sv);desired[first]=target
        for i in nz[1:]: desired[i]=''
        if cv!=desired:
            for i,(a,b) in enumerate(cp[pid].runs):
                new=escape(desired[i]).encode('utf-8')
                if current[a:b]!=new: changes.append((a,b,new))
            changed.append(pid)
        runs=[{'run':i+1,'old':x,'new':desired[i]} for i,x in enumerate(sv) if x!=desired[i]]
        e=by.get(pid,{})
        e.update({
            'locator':r['locator'],'para_id':pid,'status':'approved',
            'kind':'remaining_universal_claims_final_closure',
            'runs':runs,
            'evidence':list(dict.fromkeys([*(e.get('evidence') or []),r['locator'],
                'formal/RemainingUniversalClaimsClosure.lean',
                'review/remaining-universal-claims-final-closure.md'])),
            'inference_effect':'اغلاق الدعوى الكلية الاصلية على تعريفات الكتاب وحصرها الكامل من غير تغيير العنوان او الكم او الجهة',
            'dependent_review':'review/remaining-universal-claims-final-closure.md',
            'formatting_policy':'preserve-existing-paragraph-format-v1'
        })
        by[pid]=e
        audit.append({'locator':r['locator'],'para_id':pid,'old':cur,'new':target})

    out=current
    for a,b,new in sorted(changes,key=lambda x:x[0],reverse=True):
        out=out[:a]+new+out[b:]

    rr=ET.fromstring(out)
    after={p.get(W14+'paraId'):ET.tostring(p) for p in rr.iter(W+'p') if p.get(W14+'paraId')}
    assert list(before)==list(after)
    cs=set(changed)
    assert all(before[k]==after[k] for k in before if k not in cs)
    texts={p.get(W14+'paraId'):''.join(t.text or '' for t in p.iter(W+'t')) for p in rr.iter(W+'p') if p.get(W14+'paraId')}
    assert all(texts[r['para_id']]==r['new_text'] for r in rec)
    for tag,items in protected_before.items():
        assert items==[ET.tostring(x) for x in rr.iter(tag)],tag

    newledger=[];seen=set()
    for e in ledger:
        pid=e['para_id'];newledger.append(by[pid]);seen.add(pid)
    for pid in ids-seen:newledger.append(by[pid])

    if changes:
        tmp=path.with_suffix('.remaining-universal.tmp')
        with ZipFile(path) as zin,ZipFile(tmp,'w') as zout:
            zout.comment=zin.comment
            for item in zin.infolist():
                zout.writestr(copy(item),out if item.filename==DOC else zin.read(item.filename))
        with ZipFile(path) as a,ZipFile(tmp) as b:
            assert b.testzip() is None
            assert a.namelist()==b.namelist()
            assert all(a.read(k)==b.read(k) for k in a.namelist() if k!=DOC)
        tmp.replace(path)

    LEDGER.write_text(json.dumps(newledger,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    removed=update_state()
    REPORT.write_text(json.dumps({
        'records':len(rec),'changed':len(changed),'changed_ids':changed,
        'removed_open_rows':removed,'paragraphs':audit
    },ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print('Verified final universal closure:',len(rec),'records;',len(changed),'changed;',len(removed),'open rows removed')

if __name__=='__main__': patch()
