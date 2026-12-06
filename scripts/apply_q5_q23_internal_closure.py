#!/usr/bin/env python3
from pathlib import Path
from zipfile import ZipFile
from copy import copy, deepcopy
from xml.etree import ElementTree as ET
from xml.sax.saxutils import escape, unescape
import hashlib, json, re
from apply_verified_edits import source_paragraphs, apply_edits

ROOT=Path(__file__).resolve().parents[1]
SOURCE=ROOT/'source/r2.docx'; REVIEWED=ROOT/'edits/r2-reviewed.docx'
LEDGER=ROOT/'edits/approved.json'; MANIFEST=ROOT/'review/q5-q23-internal-closure.json'
REPORT=ROOT/'review/q5-q23-internal-closure-verification.json'
DIGEST='326899c9f7ae7e29626873a8daceaca2f9f4600cb5141f373e23a992204ffd02'
DOC='word/document.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'

def vals(xml,p): return [unescape(xml[a:b].decode('utf-8')) for a,b in p.runs]
def norm(s): return re.sub(r'\s+','',s)
def ptext(xml,p): return ''.join(vals(xml,p))

def patch(path=REVIEWED):
    path=Path(path); assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()==DIGEST
    data=json.loads(MANIFEST.read_text(encoding='utf-8'))['records']
    ids={r['para_id'] for r in data}; assert len(ids)==len(data)
    ledger=json.loads(LEDGER.read_text(encoding='utf-8'))
    by={e['para_id']:deepcopy(e) for e in ledger}
    with ZipFile(SOURCE) as z: source=z.read(DOC)
    with ZipFile(path) as z: current=z.read(DOC)
    sp=source_paragraphs(source,ids); cp=source_paragraphs(current,ids)
    assert sp.keys()==ids and cp.keys()==ids
    ledger_view=apply_edits(source,ledger)
    lp=source_paragraphs(ledger_view,ids)
    assert lp.keys()==ids
    root=ET.fromstring(current)
    before={p.get(W14+'paraId'):ET.tostring(p) for p in root.iter(W+'p') if p.get(W14+'paraId')}
    changes=[]; changed=[]; audit=[]
    for r in data:
        pid=r['para_id']; target=r['new_text']; assert r['locator']==f"document:{sp[pid].ordinal:05d}",pid
        node=next(p for p in root.iter(W+'p') if p.get(W14+'paraId')==pid)
        assert not list(node.iter(M+'oMath')),pid
        assert not list(node.iter(W+'fldChar')),pid
        cur=ptext(current,cp[pid])
        expected=ptext(ledger_view,lp[pid])
        if cur!=target:
            assert norm(cur)==norm(expected),(pid,'current target text differs from approved ledger',cur,expected)
            cv=vals(current,cp[pid]); nz=[i for i,x in enumerate(cv) if x]; assert nz,pid; first=nz[0]
            for i,(a,b) in enumerate(cp[pid].runs):
                new=escape(target if i==first else '').encode('utf-8')
                if current[a:b]!=new: changes.append((a,b,new))
            changed.append(pid)
        sv=vals(source,sp[pid]); sn=[i for i,x in enumerate(sv) if x]; assert sn,pid; first=sn[0]
        runs=[{'run':i+1,'old':x,'new':target if i==first else ''} for i,x in enumerate(sv)
              if x and x!=(target if i==first else '')]
        e=by.get(pid,{})
        e.update({'locator':r['locator'],'para_id':pid,'status':'approved','kind':'internal_scope_closure',
                  'runs':runs,'evidence':list(dict.fromkeys([*(e.get('evidence') or []),r['locator'],
                    'formal/Q5Q23InternalClosure.lean','review/q5-q23-internal-closure.md'])),
                  'inference_effect':'اغلاق الحصر في الجهة المعرفة مع منع نقل حكم الاثبات الى نفي عيني اوسع',
                  'dependent_review':'review/q5-q23-internal-closure.md',
                  'formatting_policy':'regular-proof-prose-v1'})
        by[pid]=e; audit.append({'locator':r['locator'],'para_id':pid,'old':cur,'new':target})
    out=current
    for a,b,new in sorted(changes,key=lambda x:x[0],reverse=True): out=out[:a]+new+out[b:]
    rr=ET.fromstring(out)
    after={p.get(W14+'paraId'):ET.tostring(p) for p in rr.iter(W+'p') if p.get(W14+'paraId')}
    assert list(before)==list(after)
    changed_set=set(changed)
    assert all(before[k]==after[k] for k in before if k not in changed_set)
    text_by={p.get(W14+'paraId'):''.join(t.text or '' for t in p.iter(W+'t')) for p in rr.iter(W+'p') if p.get(W14+'paraId')}
    assert all(text_by[r['para_id']]==r['new_text'] for r in data)
    for tag in (M+'oMath',W+'bookmarkStart',W+'bookmarkEnd',W+'sectPr',W+'fldChar',W+'instrText'):
        assert [ET.tostring(x) for x in root.iter(tag)]==[ET.tostring(x) for x in rr.iter(tag)],tag
    newledger=[];seen=set()
    for e in ledger:
        pid=e['para_id']; newledger.append(by[pid]); seen.add(pid)
    for pid in ids-seen:newledger.append(by[pid])
    if changes:
        tmp=path.with_suffix('.q5q23.tmp')
        with ZipFile(path) as zin,ZipFile(tmp,'w') as zout:
            zout.comment=zin.comment
            for item in zin.infolist():zout.writestr(copy(item),out if item.filename==DOC else zin.read(item.filename))
        with ZipFile(path) as a,ZipFile(tmp) as b:
            assert b.testzip() is None and a.namelist()==b.namelist()
            assert all(a.read(k)==b.read(k) for k in a.namelist() if k!=DOC)
        tmp.replace(path)
    LEDGER.write_text(json.dumps(newledger,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    REPORT.write_text(json.dumps({'records':len(data),'changed':len(changed),'changed_ids':changed,'paragraphs':audit},ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print('Verified Q5 Q23 internal closure and introduction notices:',len(data),'records;',len(changed),'changed')

if __name__=='__main__': patch()
