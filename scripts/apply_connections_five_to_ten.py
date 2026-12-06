#!/usr/bin/env python3
from pathlib import Path
from zipfile import ZipFile
from copy import copy, deepcopy
from xml.sax.saxutils import escape, unescape
import json, hashlib, re
from apply_verified_edits import source_paragraphs, apply_edits

ROOT=Path(__file__).resolve().parents[1]
SOURCE=ROOT/'source/r2.docx'; REVIEWED=ROOT/'edits/r2-reviewed.docx'
LEDGER=ROOT/'edits/approved.json'; MANIFEST=ROOT/'review/connections-five-to-ten-closure.json'
VERIFY=ROOT/'review/connections-five-to-ten-closure-verification.json'
DIGEST='326899c9f7ae7e29626873a8daceaca2f9f4600cb5141f373e23a992204ffd02'
DOC='word/document.xml'

def vals(xml,p):
    return [unescape(xml[a:b].decode('utf-8')) for a,b in p.runs]

def ptext(xml,p):
    return ''.join(vals(xml,p))

def norm(s):
    return re.sub(r'\s+','',s)

def target_run_values(source_values, text, toc=False):
    nz=[i for i,x in enumerate(source_values) if x]
    assert nz
    first=nz[0]
    out=list(source_values)
    if toc:
        out[first]=text
        for i in nz[1:]:
            if not re.fullmatch(r'\d+', source_values[i].strip()):
                out[i]=''
    else:
        for i in nz:
            out[i]=text if i==first else ''
    return out

def main():
    open_text=(ROOT/'review/open-issues.md').read_text(encoding='utf-8')
    protected=('| الوصل 8.5 |','| الوصل 9 |','| الوصل 10 |')
    if any(row in open_text for row in protected):
        import subprocess
        subprocess.run(['git','checkout','--','formal/verification.txt'],cwd=ROOT,check=False)
        print('Historical 5-10 closure disabled: original universal claims remain open')
        return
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

    ledger_view=apply_edits(source,ledger)
    sp=source_paragraphs(source,ids)
    cp=source_paragraphs(current,ids)
    lp=source_paragraphs(ledger_view,ids)
    assert sp.keys()==cp.keys()==lp.keys()==ids

    changes=[]
    audit=[]
    for r in records:
        pid=r['para_id']; src=sp[pid]; cur=cp[pid]; led=lp[pid]
        assert r['locator']==f'document:{src.ordinal:05d}',pid
        cur_text=ptext(current,cur)
        led_text=ptext(ledger_view,led)
        # Existing formatting transactions may differ bytewise, but target text must
        # still agree with the approved textual ledger before this batch.
        assert norm(cur_text)==norm(led_text),(pid,'current text differs from approved ledger',cur_text,led_text)
        sv=vals(source,src); cv=vals(current,cur)
        assert len(sv)==len(cv),(pid,'run-count drift')
        desired=target_run_values(sv,r['new_text'],bool(r.get('toc_title')))
        for i,(a,b) in enumerate(cur.runs):
            new=escape(desired[i]).encode('utf-8')
            if current[a:b]!=new:
                changes.append((a,b,new))
        runs=[]
        for i,x in enumerate(sv):
            if x!=desired[i]:
                runs.append({'run':i+1,'old':x,'new':desired[i]})
        e=by.get(pid,{})
        e.update({'locator':r['locator'],'para_id':pid,'status':'approved','kind':'connections_5_10_closure',
                  'runs':runs,'evidence':list(dict.fromkeys([*(e.get('evidence') or []),r['locator'],
                    'formal/ConnectionsFiveToTenClosure.lean','review/connections-five-to-ten-closure.md'])),
                  'inference_effect':'اغلاق الوصول 5 الى 10 مع ضبط الكم والنطاق وشرط القبول',
                  'dependent_review':'review/connections-five-to-ten-closure.md',
                  'formatting_policy':'regular-proof-prose-v1'})
        by[pid]=e
        audit.append({'para_id':pid,'locator':r['locator'],'old':cur_text,'new':r['new_text'],'toc_title':bool(r.get('toc_title'))})

    out=current
    for a,b,new in sorted(changes,key=lambda x:x[0],reverse=True):
        out=out[:a]+new+out[b:]

    newledger=[]; seen=set()
    for e in ledger:
        pid=e['para_id']; newledger.append(by[pid]); seen.add(pid)
    for pid in ids-seen: newledger.append(by[pid])

    # Verify target paragraphs in both the locally patched Word and the source+ledger view.
    patched=source_paragraphs(out,ids)
    regenerated=apply_edits(source,newledger)
    regen=source_paragraphs(regenerated,ids)
    assert patched.keys()==regen.keys()==ids
    for r in records:
        pid=r['para_id']
        pt=ptext(out,patched[pid])
        rt=ptext(regenerated,regen[pid])
        if r.get('toc_title'):
            assert norm(pt).startswith(norm(r['new_text'])),(pid,pt)
            assert norm(rt).startswith(norm(r['new_text'])),(pid,rt)
            srcv=vals(source,sp[pid])
            page=[x for x in srcv if re.fullmatch(r'\d+',x.strip())]
            if page:
                assert page[-1] in pt and page[-1] in rt,(pid,'TOC page result lost',page[-1],pt,rt)
        else:
            assert pt==r['new_text'],(pid,pt,r['new_text'])
            assert rt==r['new_text'],(pid,rt,r['new_text'])

    tmp=REVIEWED.with_suffix('.connections510.tmp')
    with ZipFile(REVIEWED) as zin,ZipFile(tmp,'w') as zout:
        zout.comment=zin.comment
        for item in zin.infolist():
            zout.writestr(copy(item),out if item.filename==DOC else zin.read(item.filename))
    with ZipFile(tmp) as z:
        assert z.testzip() is None and z.namelist()==names
        assert all(z.read(n)==other[n] for n in names if n!=DOC)
    tmp.replace(REVIEWED)
    LEDGER.write_text(json.dumps(newledger,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    VERIFY.write_text(json.dumps({'records':len(records),'changed':len(records),
        'word_sha256':hashlib.sha256(REVIEWED.read_bytes()).hexdigest(),
        'changed_ids':[r['para_id'] for r in records],
        'toc_titles_preserved':[r['para_id'] for r in records if r.get('toc_title')],
        'paragraphs':audit},ensure_ascii=False,indent=2)+'\n',encoding='utf-8')

    p=ROOT/'review/open-issues.md'; text=p.read_text(encoding='utf-8')
    lines=text.splitlines()
    removed=[x for x in lines if x.startswith('| الوصل 10 |')]
    assert len(removed) <= 1
    if removed:
        p.write_text('\n'.join(x for x in lines if not x.startswith('| الوصل 10 |'))+'\n',encoding='utf-8')

    p=ROOT/'review/accepted-edits.md'; text=p.read_text(encoding='utf-8').rstrip()
    marker='## اغلاق الوصول 5 الى 10'
    if marker not in text:
        text += '\n\n'+marker+'\n\nاعتمدت مراجعة الوصول 5 الى 10 بعد ضبط معيار الصدق الموزع وموضوع القبول وعدم الحد والوحدة العددية والدوام المرحلي وتقييد الوصل 10 بجهة القبول وصححت الاحالات التابعة [التقرير](connections-five-to-ten-closure.md)\n'
    p.write_text(text+'\n',encoding='utf-8')

    p=ROOT/'review/CONTINUATION.md'; text=p.read_text(encoding='utf-8')
    note='اغلقت مراجعة الوصول 5 الى 10 على الصيغ المصححة بعد فصل المصحح الموزع عن الواحد العددي وموضوع القبول عن الاول المطلق والدوام المرحلي عن الهوية العددية وتقييد الوصل 10 بجهة القبول [التقرير](connections-five-to-ten-closure.md)\n\n'
    marker2='## الحالة الحالية المعتمدة\n\n'
    if note.strip() not in text:
        assert marker2 in text
        text=text.replace(marker2,marker2+note,1)
    p.write_text(text,encoding='utf-8')
    print('Applied connections 5-10 closure',len(records),'paragraphs')

if __name__=='__main__':
    main()
