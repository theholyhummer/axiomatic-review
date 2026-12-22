"""Replay and verify the exact direct proof of Qabli V's definition nun."""
from copy import deepcopy
import json
from pathlib import Path

W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
PID='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
SPACE='{http://www.w3.org/XML/1998/namespace}space'
LEDGER=Path(__file__).resolve().parents[1]/'review/qabli-one-ordered-native-review.json'
CLAIM='0B4C26E2'
TITLE='037C5E15'
ROWS=('55320506','7AF79643','074C7570','1B420F26','504BE6E4','0AE59A9D','25692E16')
EXIT='4F19CC8C'
SIGNAL_IDS=tuple(f'{0x76EB10E0+i:08X}' for i in range(5))
IDS=(TITLE,*ROWS)
PROFILE={'title':TITLE,'rows':list(ROWS),'removed_division':ROWS[1]}


def texts(p):
    return [t.text or '' for t in p.iter(W+'t')]


def orders(root):
    ledger=json.loads(LEDGER.read_text(encoding='utf-8'))['paragraphs']
    if not set(IDS)&ledger.keys():
        return None
    assert set(IDS)<=ledger.keys(), 'partial nun review'
    out={k:ledger[k] for k in IDS}
    for k,entry in out.items():
        p=1 if k==TITLE else 3
        assert len(entry['before'])==len(entry['after'])==p,(k,'nun run arity')
        assert entry['before']!=entry['after'],(k,'missing scope change')
        if k!=TITLE:
            assert entry['before'][:2]==entry['after'][:2]==['',''],k
    return out


def locate(root):
    wanted={CLAIM,EXIT,*IDS}
    found={}
    for p in root.iter(W+'p'):
        k=p.get(PID)
        if k in wanted:
            assert k not in found,(k,'duplicate nun anchor')
            found[k]=p
    assert set(found)==wanted,('missing nun anchors',wanted-set(found))
    body=root.find(W+'body')
    assert found[TITLE].getparent() is body and found[TITLE].getprevious() is found[CLAIM]
    return found,body


def boundary(last, exit_p, body, *, allow_staging=False):
    """Only the exact pre-appendix five-paragraph owner may intervene."""
    p=last.getnext()
    if p is exit_p:
        return
    assert allow_staging,'nun final boundary has content before next heading'
    from proof_explanation_appendix import find_contents, rows as signal_rows
    assert find_contents(body) is None,'nun temporary signal cannot coexist with appendix'
    manifest=LEDGER.with_name('preliminaries-proof-signals.json')
    title=json.loads(manifest.read_text(encoding='utf-8'))['title']
    sig,=(r for r in signal_rows(LEDGER.parent) if r['id']==SIGNAL_IDS[0])
    assert tuple(sig['pids'])==SIGNAL_IDS and sig['before']==EXIT, 'nun signal manifest anchor'
    for pid, value in zip(SIGNAL_IDS,(title,*sig['paras']),strict=True):
        assert p is not None and p.tag==W+'p' and p.getparent() is body
        assert p.get(PID)==pid and texts(p)==[value],(pid,'unexpected nun staged signal text or position')
        assert sum(q.get(PID)==pid for q in body.iter(W+'p'))==1,(pid,'duplicate nun signal')
        p=p.getnext()
    assert p is exit_p,'nun signal does not meet next heading'


def verify(root, ledger=None, *, allow_staging=False):
    ledger=orders(root) if ledger is None else ledger
    if ledger is None:
        return None
    found,body=locate(root)
    title=found[TITLE]
    if texts(title)==ledger[TITLE]['before']:
        historic=title.getnext()
        assert historic.tag==W+'tbl' and historic.getnext() is found[EXIT], 'nun historic carrier drift'
        caption=historic.find(W+'tblPr/'+W+'tblCaption')
        assert caption is not None and caption.get(W+'val')=='QabliFitch', 'nun historic caption'
        nids=tuple(p.get(PID) for p in historic.iter(W+'p') if p.get(PID))
        assert nids==ROWS, 'nun historic ordered identities'
        historical=tuple(texts(found[k]) for k in ROWS)
        assert historical in (tuple(ledger[k]['before'] for k in ROWS),
                              tuple(ledger[k].get('previous_published',ledger[k]['before']) for k in ROWS)), (
                                  'nun historic unrecognized prose')
        divs=[t for t in historic.iter(W+'tbl')
              if (c:=t.find(W+'tblPr/'+W+'tblCaption')) is not None
              and c.get(W+'val')=='QabliExhaustiveDivision']
        assert len(divs)==1, 'nun historic fork count'
        assert tuple(p.get(PID) for p in divs[0].iter(W+'p') if p.get(PID))==ROWS[2:5], 'nun historic fork branches'
        return None
    assert texts(title)==ledger[TITLE]['after'], 'nun final rubric drift'
    p=title
    for i,k in enumerate(ROWS,1):
        q=found[k]
        assert p.getnext() is q and q.getparent() is body,(k,'not a consecutive direct body proof row')
        old=[str(i)+' ',*ledger[k]['after']];actual=texts(q)
        if actual!=old:
            from review_author_style_safe17 import load as exact_author_style
            r=exact_author_style().get(k)
            assert r is not None and r['old_slots']==old and r['new_slots']==actual,(k,'nun number/native prose drift')
        prop=q.find(W+'pPr')
        assert prop is not None and prop.find(W+'bidi') is not None,(k,'nun direction drift')
        assert not list(q.iter(W+'pBdr')) and not list(q.iter(W+'numPr')),(k,'nun proof rail or automatic number')
        children=list(q)
        runs=q.findall(W+'r')
        assert len(runs)==4 and children==[prop,*runs],(k,'unexpected nun direct proof runs')
        number=runs[0]; number_ts=list(number.iter(W+'t'))
        assert len(number_ts)==1 and number_ts[0].get(SPACE)=='preserve',(k,'nun number spacing')
        assert all(x.tag in (W+'rPr',W+'t') for x in number),(k,'invalid number run')
        p=q
    boundary(p,found[EXIT],body,allow_staging=allow_staging)
    return dict(PROFILE)


def replay_published(root):
    """Remove only the exact inserted number run and roll back reviewed prose for upstream replay."""
    ledger=orders(root)
    if ledger is None:
        return False
    found,body=locate(root)
    authored=[found[k].getparent() is body for k in ROWS]
    if not any(authored):
        return False
    assert all(authored),'partly flat published nun'
    verify(root,ledger)
    for k in IDS:
        p=found[k]
        if k!=TITLE:
            p.remove(p.findall(W+'r')[0])
        nodes=list(p.iter(W+'t'))
        assert texts(p)==ledger[k]['after'],k
        for node,s in zip(nodes,ledger[k]['before'],strict=True):
            node.text=s
    return True


def check_replay(root):
    """The standard flattened-table restoration must recover this exact carrier."""
    ledger=orders(root)
    found,body=locate(root)
    assert all(texts(found[k])==ledger[k]['before'] for k in IDS),'nun historical replay text drift'
    table=found[TITLE].getnext()
    assert table.tag==W+'tbl' and table.getnext() is found[EXIT],'nun historical replay topology'
    assert tuple(p.get(PID) for p in table.iter(W+'p') if p.get(PID))==ROWS,'nun restored carrier identity'
    return list(IDS)


def flatten(root, rows, cap):
    """Own only the scoped, post-strip carrier; retain original run styles and numbering."""
    ledger=orders(root)
    if ledger is None:
        return None
    found,body=locate(root)
    assert all(texts(found[k])==ledger[k]['after'] for k in IDS), 'mixed/unapproved nun source'
    title=found[TITLE]
    table=title.getnext()
    assert cap(table)=='QabliFitch','unexpected nun carrier'
    boundary(table,found[EXIT],body,allow_staging=True)
    rr=rows(table)
    assert [(s['n'],s['pid']) for s in rr]==list(enumerate(ROWS,1)), 'nun row sequence'
    assert tuple(s['depth'] for s in rr)==(1,1,2,2,2,1,0), 'nun source carrier depth'
    assert not any(cap(t)=='QabliExhaustiveDivision' for t in table.iter(W+'tbl')), 'nun source carrier not stripped'
    made=[]
    original_numbers={}
    for i,s in enumerate(rr,1):
        cs=s['tr'].findall(W+'tc')
        num,=cs[0].findall(W+'p')
        nr,=num.findall(W+'r')
        p,=cs[-1].findall(W+'p')
        assert p is found[s['pid']] and len(p.findall(W+'r'))==3,(s['pid'],'nun source runs')
        original_numbers[s['pid']]=''.join(texts(nr))
        assert original_numbers[s['pid']].strip()==str(i),(s['pid'],'nun native number')
        nr=deepcopy(nr); nt,=nr.findall(W+'t')
        nt.text=str(i)+' '; nt.set(SPACE,'preserve')
        made.append(deepcopy(p)); made[-1].insert(1,nr)
    j=body.index(table)
    body.remove(table)
    for i,p in enumerate(made):
        body.insert(j+i,p)
    return verify(root,ledger,allow_staging=True), original_numbers
