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
LEDGER=ROOT/'edits/approved.json'; MANIFEST=ROOT/'review/connections-one-to-five-final-closure.json'
REPORT=ROOT/'review/connections-one-to-five-final-closure-verification.json'
DIGEST='326899c9f7ae7e29626873a8daceaca2f9f4600cb5141f373e23a992204ffd02'
DOC='word/document.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'

def vals(xml,p): return [unescape(xml[a:b].decode('utf-8')) for a,b in p.runs]
def ptext(xml,p): return ''.join(vals(xml,p))
def norm(s): return re.sub(r'\s+','',s)

def patch(path=REVIEWED):
    path=Path(path); assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()==DIGEST
    records=json.loads(MANIFEST.read_text(encoding='utf-8'))['records']
    ids={r['para_id'] for r in records}; assert len(ids)==len(records)
    ledger=json.loads(LEDGER.read_text(encoding='utf-8'))
    by={e['para_id']:deepcopy(e) for e in ledger}
    with ZipFile(SOURCE) as z: source=z.read(DOC)
    with ZipFile(path) as z: current=z.read(DOC)
    ledger_view=apply_edits(source,ledger)
    sp=source_paragraphs(source,ids); cp=source_paragraphs(current,ids); lp=source_paragraphs(ledger_view,ids)
    assert sp.keys()==ids and cp.keys()==ids and lp.keys()==ids
    root=ET.fromstring(current)
    before={p.get(W14+'paraId'):ET.tostring(p) for p in root.iter(W+'p') if p.get(W14+'paraId')}
    changes=[];changed=[];audit=[]
    for r in records:
        pid=r['para_id'];target=r['new_text'];assert r['locator']==f"document:{sp[pid].ordinal:05d}",pid
        node=next(p for p in root.iter(W+'p') if p.get(W14+'paraId')==pid)
        assert not list(node.iter(M+'oMath')),pid
        cur=ptext(current,cp[pid]); expected=ptext(ledger_view,lp[pid])
        if cur!=target:
            assert norm(cur)==norm(expected),(pid,'current target differs from approved ledger',cur,expected)
            cv=vals(current,cp[pid]);nz=[i for i,x in enumerate(cv) if x];assert nz,pid;first=nz[0]
            for i,(a,b) in enumerate(cp[pid].runs):
                new=escape(target if i==first else '').encode('utf-8')
                if current[a:b]!=new:changes.append((a,b,new))
            changed.append(pid)
        sv=vals(source,sp[pid]);sn=[i for i,x in enumerate(sv) if x];assert sn,pid;first=sn[0]
        runs=[{'run':i+1,'old':x,'new':target if i==first else ''} for i,x in enumerate(sv)
              if x and x!=(target if i==first else '')]
        e=by.get(pid,{})
        e.update({'locator':r['locator'],'para_id':pid,'status':'approved','kind':'connections_1_5_final_closure',
                  'runs':runs,'evidence':list(dict.fromkeys([*(e.get('evidence') or []),r['locator'],
                    'formal/ConnectionsOneToFiveFinalClosure.lean','review/connections-one-to-five-final-closure.md'])),
                  'inference_effect':'اغلاق الوصول 1 الى 5 مع فصل موضوع التغير عن مجرد العلاقة وفصل الصور عن مراجعها',
                  'dependent_review':'review/connections-one-to-five-final-closure.md',
                  'formatting_policy':'regular-proof-prose-v1'})
        by[pid]=e;audit.append({'locator':r['locator'],'para_id':pid,'old':cur,'new':target})
    out=current
    for a,b,new in sorted(changes,key=lambda x:x[0],reverse=True):out=out[:a]+new+out[b:]
    rr=ET.fromstring(out)
    after={p.get(W14+'paraId'):ET.tostring(p) for p in rr.iter(W+'p') if p.get(W14+'paraId')}
    assert list(before)==list(after)
    changed_set=set(changed)
    assert all(before[k]==after[k] for k in before if k not in changed_set)
    texts={p.get(W14+'paraId'):''.join(t.text or '' for t in p.iter(W+'t')) for p in rr.iter(W+'p') if p.get(W14+'paraId')}
    assert all(texts[r['para_id']]==r['new_text'] for r in records)
    for tag in (M+'oMath',W+'bookmarkStart',W+'bookmarkEnd',W+'sectPr',W+'fldChar',W+'instrText'):
        assert [ET.tostring(x) for x in root.iter(tag)]==[ET.tostring(x) for x in rr.iter(tag)],tag
    newledger=[];seen=set()
    for e in ledger:
        pid=e['para_id'];newledger.append(by[pid]);seen.add(pid)
    for pid in ids-seen:newledger.append(by[pid])
    if changes:
        tmp=path.with_suffix('.connections15.tmp')
        with ZipFile(path) as zin,ZipFile(tmp,'w') as zout:
            zout.comment=zin.comment
            for item in zin.infolist():zout.writestr(copy(item),out if item.filename==DOC else zin.read(item.filename))
        with ZipFile(path) as a,ZipFile(tmp) as b:
            assert b.testzip() is None and a.namelist()==b.namelist()
            assert all(a.read(k)==b.read(k) for k in a.namelist() if k!=DOC)
        tmp.replace(path)
    LEDGER.write_text(json.dumps(newledger,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    REPORT.write_text(json.dumps({'records':len(records),'changed':len(changed),'changed_ids':changed,'paragraphs':audit},ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print('Verified final closure of connections 1-5:',len(records),'records;',len(changed),'changed')

if __name__=='__main__':patch()
