#!/usr/bin/env python3
from pathlib import Path
from zipfile import ZipFile
from copy import copy, deepcopy
from xml.sax.saxutils import unescape
import json, hashlib, re, tempfile, os
from apply_verified_edits import source_paragraphs, apply_edits

ROOT=Path(__file__).resolve().parents[1]
SOURCE=ROOT/'source/r2.docx'; REVIEWED=ROOT/'edits/r2-reviewed.docx'
LEDGER=ROOT/'edits/approved.json'; MANIFEST=ROOT/'review/connections-five-to-ten-closure.json'
VERIFY=ROOT/'review/connections-five-to-ten-closure-verification.json'
DIGEST='326899c9f7ae7e29626873a8daceaca2f9f4600cb5141f373e23a992204ffd02'
DOC='word/document.xml'

def vals(xml,p): return [unescape(xml[a:b].decode('utf-8')) for a,b in p.runs]
def norm(s): return re.sub(r'\s+','',s)

def main():
    assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()==DIGEST
    records=json.loads(MANIFEST.read_text(encoding='utf-8'))['records']
    ids={r['para_id'] for r in records}; assert len(ids)==len(records)
    ledger=json.loads(LEDGER.read_text(encoding='utf-8'))
    by={e['para_id']:deepcopy(e) for e in ledger}
    with ZipFile(SOURCE) as z: source=z.read(DOC)
    with ZipFile(REVIEWED) as z:
        assert z.testzip() is None
        current=z.read(DOC)
        names=z.namelist()
        other={n:z.read(n) for n in names if n!=DOC}
    baseline=apply_edits(source,ledger)
    assert baseline==current,'reviewed Word differs from approved ledger before batch'
    sp=source_paragraphs(source,ids); assert sp.keys()==ids
    for r in records:
        pid=r['para_id'];p=sp[pid]
        assert r['locator']==f'document:{p.ordinal:05d}',pid
        sv=vals(source,p); nz=[i for i,x in enumerate(sv) if x]; assert nz,pid; first=nz[0]
        runs=[]
        for i,x in enumerate(sv):
            target=r['new_text'] if i==first else ''
            if x and x!=target: runs.append({'run':i+1,'old':x,'new':target})
        e=by.get(pid,{})
        e.update({'locator':r['locator'],'para_id':pid,'status':'approved','kind':'connections_5_10_closure',
                  'runs':runs,'evidence':list(dict.fromkeys([*(e.get('evidence') or []),r['locator'],
                    'formal/ConnectionsFiveToTenClosure.lean','review/connections-five-to-ten-closure.md'])),
                  'inference_effect':'اغلاق الوصول 5 الى 10 مع ضبط الكم والنطاق وشرط القبول',
                  'dependent_review':'review/connections-five-to-ten-closure.md',
                  'formatting_policy':'regular-proof-prose-v1'})
        by[pid]=e
    newledger=[];seen=set()
    for e in ledger:
        pid=e['para_id'];newledger.append(by[pid]);seen.add(pid)
    for pid in ids-seen:newledger.append(by[pid])
    newdoc=apply_edits(source,newledger)
    assert newdoc!=current
    target_texts={p.para_id if hasattr(p,'para_id') else None for p in []}
    cp=source_paragraphs(newdoc,ids)
    assert cp.keys()==ids
    for r in records:
        txt=''.join(vals(newdoc,cp[r['para_id']]))
        assert txt==r['new_text'],(r['para_id'],txt,r['new_text'])
    tmp=REVIEWED.with_suffix('.connections510.tmp')
    with ZipFile(REVIEWED) as zin, ZipFile(tmp,'w') as zout:
        zout.comment=zin.comment
        for item in zin.infolist():
            zout.writestr(copy(item),newdoc if item.filename==DOC else zin.read(item.filename))
    with ZipFile(tmp) as z:
        assert z.testzip() is None and z.namelist()==names
        assert all(z.read(n)==other[n] for n in names if n!=DOC)
    tmp.replace(REVIEWED)
    LEDGER.write_text(json.dumps(newledger,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    VERIFY.write_text(json.dumps({'records':len(records),'changed':len(records),
        'word_sha256':hashlib.sha256(REVIEWED.read_bytes()).hexdigest(),
        'changed_ids':[r['para_id'] for r in records]},ensure_ascii=False,indent=2)+'\n',encoding='utf-8')

    p=ROOT/'review/open-issues.md'; s=p.read_text(encoding='utf-8')
    lines=s.splitlines()
    removed=[x for x in lines if x.startswith('| الوصل 10 |')]
    assert len(removed)==1
    p.write_text('\n'.join(x for x in lines if not x.startswith('| الوصل 10 |'))+'\n',encoding='utf-8')
    p=ROOT/'review/accepted-edits.md'; s=p.read_text(encoding='utf-8').rstrip()
    marker='## اغلاق الوصول 5 الى 10'
    if marker not in s:
        s += '\n\n'+marker+'\n\nاعتمدت مراجعة الوصول 5 الى 10 بعد ضبط معيار الصدق الموزع وموضوع القبول وعدم الحد والوحدة العددية والدوام المرحلي وتقييد الوصل 10 بجهة القبول وصححت الاحالات التابعة [التقرير](connections-five-to-ten-closure.md)\n'
    p.write_text(s+'\n',encoding='utf-8')
    p=ROOT/'review/CONTINUATION.md'; s=p.read_text(encoding='utf-8')
    note='اغلقت مراجعة الوصول 5 الى 10 على الصيغ المصححة بعد فصل المصحح الموزع عن الواحد العددي وموضوع القبول عن الاول المطلق والدوام المرحلي عن الهوية العددية وتقييد الوصل 10 بجهة القبول [التقرير](connections-five-to-ten-closure.md)\n\n'
    marker2='## الحالة الحالية المعتمدة\n\n'
    if note.strip() not in s:
        assert marker2 in s
        s=s.replace(marker2,marker2+note,1)
    p.write_text(s,encoding='utf-8')
    print('Applied connections 5-10 closure',len(records),'paragraphs')

if __name__=='__main__': main()
