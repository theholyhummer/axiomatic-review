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
LEDGER=ROOT/'edits/approved.json'
MANIFEST=ROOT/'review/connections-eight-and-twenty-one-closure.json'
VERIFY=ROOT/'review/connections-eight-and-twenty-one-closure-verification.json'
DIGEST='326899c9f7ae7e29626873a8daceaca2f9f4600cb5141f373e23a992204ffd02'
DOC='word/document.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'

def vals(xml,p): return [unescape(xml[a:b].decode('utf-8')) for a,b in p.runs]
def ptext(xml,p): return ''.join(vals(xml,p))
def norm(s): return re.sub(r'\s+','',s)

def update_reviews():
    p=ROOT/'review/open-issues.md'
    s=p.read_text(encoding='utf-8')
    s='\n'.join(line for line in s.split('\n') if not re.match(r'^\| الوصل 21 \|',line))
    p.write_text(s,encoding='utf-8')
    note='استعيد الوصل 8 على منطوقه الاصلي في لا تناهي الهيولى من جهة الامكان بمعنى انتفاء الحد الذاتي المانع اعتمادا على حد الهيولى القابل لكل صورة بالاعم لا على مجرد القابلية واغلق الوصل 21 بعد ان صار بقاء عين الحامل ثابتا من الوصل 9 فلا يستخرج من محدودية الفعل وحدها'
    for rel in ['review/CONTINUATION.md','review/accepted-edits.md']:
        q=ROOT/rel;t=q.read_text(encoding='utf-8')
        if note not in t:
            if rel.endswith('CONTINUATION.md'):t=note+'\n\n'+t
            else:t=t.rstrip()+'\n\n## استعادة الوصل 8 واغلاق الوصل 21\n\n'+note+'\n'
            q.write_text(t,encoding='utf-8')
    q=ROOT/'review/connections-five-to-ten-closure.md'
    t=q.read_text(encoding='utf-8')
    if note not in t:q.write_text(t.rstrip()+'\n\n## استعادة الوصل 8\n\n'+note+'\n',encoding='utf-8')
    q=ROOT/'review/connections-twenty-one-to-twenty-five-audit.md'
    t=q.read_text(encoding='utf-8')
    if note not in t:q.write_text(t.rstrip()+'\n\n## تحديث الوصل 21\n\n'+note+'\n',encoding='utf-8')

def patch():
    assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()==DIGEST
    records=json.loads(MANIFEST.read_text(encoding='utf-8'))['records']
    ids={r['para_id'] for r in records}
    ledger=json.loads(LEDGER.read_text(encoding='utf-8'))
    by={e['para_id']:deepcopy(e) for e in ledger}
    with ZipFile(SOURCE) as z:source=z.read(DOC)
    with ZipFile(REVIEWED) as z:current=z.read(DOC)
    ledger_view=apply_edits(source,ledger)
    sp=source_paragraphs(source,ids);cp=source_paragraphs(current,ids);lp=source_paragraphs(ledger_view,ids)
    assert sp.keys()==ids and cp.keys()==ids and lp.keys()==ids
    root=ET.fromstring(current)
    before={p.get(W14+'paraId'):ET.tostring(p) for p in root.iter(W+'p') if p.get(W14+'paraId')}
    changes=[];changed=[];audit=[]
    for r in records:
        pid=r['para_id'];target=r['new_text']
        assert r['locator']==f"document:{sp[pid].ordinal:05d}"
        node=next(p for p in root.iter(W+'p') if p.get(W14+'paraId')==pid)
        assert not list(node.iter(M+'oMath'))
        cur=ptext(current,cp[pid]);expected=ptext(ledger_view,lp[pid])
        if cur!=target:
            assert norm(cur)==norm(expected),(pid,cur,expected)
            cv=vals(current,cp[pid]);nz=[i for i,x in enumerate(cv) if x];assert nz;first=nz[0]
            for i,(a,b) in enumerate(cp[pid].runs):
                new=escape(target if i==first else '').encode('utf-8')
                if current[a:b]!=new:changes.append((a,b,new))
            changed.append(pid)
        sv=vals(source,sp[pid]);nz=[i for i,x in enumerate(sv) if x];assert nz;first=nz[0]
        runs=[{'run':i+1,'old':x,'new':target if i==first else ''} for i,x in enumerate(sv) if x and x!=(target if i==first else '')]
        e=by.get(pid,{})
        e.update({'locator':r['locator'],'para_id':pid,'status':'approved','kind':'connections_8_21_closure',
          'runs':runs,'evidence':list(dict.fromkeys([*(e.get('evidence') or []),r['locator'],
            'formal/ConnectionsEightAndTwentyOneClosure.lean','review/connections-eight-and-twenty-one-closure.md'])),
          'inference_effect':'استعادة منطوق الوصل 8 واغلاق الوصل 21 بجسر دوام عين الهيولى من الوصل 9',
          'dependent_review':'review/connections-eight-and-twenty-one-closure.md','formatting_policy':'regular-proof-prose-v1'})
        by[pid]=e;audit.append({'locator':r['locator'],'para_id':pid,'old':cur,'new':target})
    out=current
    for a,b,new in sorted(changes,key=lambda x:x[0],reverse=True):out=out[:a]+new+out[b:]
    rr=ET.fromstring(out)
    after={p.get(W14+'paraId'):ET.tostring(p) for p in rr.iter(W+'p') if p.get(W14+'paraId')}
    assert list(before)==list(after)
    cs=set(changed);assert all(before[k]==after[k] for k in before if k not in cs)
    texts={p.get(W14+'paraId'):''.join(t.text or '' for t in p.iter(W+'t')) for p in rr.iter(W+'p') if p.get(W14+'paraId')}
    assert all(texts[r['para_id']]==r['new_text'] for r in records)
    for tag in (M+'oMath',W+'bookmarkStart',W+'bookmarkEnd',W+'sectPr',W+'fldChar',W+'instrText'):
        assert [ET.tostring(x) for x in root.iter(tag)]==[ET.tostring(x) for x in rr.iter(tag)],tag
    newledger=[];seen=set()
    for e in ledger:
        pid=e['para_id'];newledger.append(by[pid]);seen.add(pid)
    for pid in ids-seen:newledger.append(by[pid])
    if changes:
        tmp=REVIEWED.with_suffix('.w8w21.tmp')
        with ZipFile(REVIEWED) as zin,ZipFile(tmp,'w') as zout:
            zout.comment=zin.comment
            for item in zin.infolist():zout.writestr(copy(item),out if item.filename==DOC else zin.read(item.filename))
        with ZipFile(REVIEWED) as a,ZipFile(tmp) as b:
            assert b.testzip() is None and a.namelist()==b.namelist()
            assert all(a.read(k)==b.read(k) for k in a.namelist() if k!=DOC)
        tmp.replace(REVIEWED)
    LEDGER.write_text(json.dumps(newledger,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    update_reviews()
    VERIFY.write_text(json.dumps({'records':len(records),'changed':len(changed),'changed_ids':changed,'paragraphs':audit},ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print('Verified W8 restoration and W21 closure:',len(records),'records;',len(changed),'changed')

if __name__=='__main__':patch()
