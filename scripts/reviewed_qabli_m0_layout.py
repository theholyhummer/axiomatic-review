"""Prepare and verify the exact reviewed M0 case structure, without changing text."""
from copy import deepcopy
import json
from pathlib import Path

from apply_qabli_exhaustive_divisions import W, PID, cap, edges, rows, width_cell, borders

LEDGER = Path(__file__).resolve().parents[1] / 'review/qabli-one-ordered-native-review.json'
STEPS = (
    '47C35AD3','2C803103','4CE50A32','09C4EC4B','62A9C1B3','2578E2AB','299C9084',
    '7660DBFC','7CE4500C','5DDFE627','718D4181','5316DBD0','2EFB8E69','03930F71',
    '3BC4057E','6A138963','0A8A9A46','024D13D9','61FF29F2',
)
HEADS = ('1564F7DA','5D8515A0','559B7424','14F91903','33414861','6A82853B',
         '6C6F67F9','08F4A7BB','2CD3768B')
T2_START = '4ED701DB'
GRID = (760,175,175,175,9181)
LEGACY = (1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,3,3,0,0)
DEPTHS = (0,0,1,1,2,2,2,2,1) + (0,)*10
OPEN = frozenset((3,4,5))


def state(root):
    ledger = json.loads(LEDGER.read_text(encoding='utf-8'))['paragraphs']
    active = set(STEPS) & set(ledger)
    if not active:
        return None
    assert active == set(STEPS), 'incomplete M0 approved proof'
    anchors = active | set(HEADS) | {T2_START}
    by = {}
    for p in root.iter(W+'p'):
        k = p.get(PID)
        if k in anchors:
            assert k not in by, ('duplicate M0 anchor', k)
            by[k] = p
    assert set(by) == anchors, ('missing M0 anchors', anchors - set(by))
    version = [all([n.text or '' for n in by[k].iter(W+'t')] == ledger[k][ver]
                   for k in STEPS) for ver in ('before','after')]
    assert sum(version) == 1, 'M0 layout cannot be applied to mixed or unknown text'
    return by if version[1] else None


def _keep(p):
    pr = p.find(W+'pPr')
    assert pr is not None
    existing = pr.findall(W+'keepNext')
    if existing:
        assert len(existing) == 1 and existing[0].get(W+'val','1') == '1'
        return
    pr.insert(1 if len(pr) and pr[0].tag==W+'pStyle' else 0,
              pr.makeelement(W+'keepNext',{W+'val':'1'}))


def _carrier(by):
    t = next(by[STEPS[0]].iterancestors(W+'tbl'))
    assert t.getparent().tag == W+'body' and cap(t) == 'QabliFitch'
    assert tuple(int(n.get(W+'w')) for n in t.find(W+'tblGrid')) == GRID
    assert [p.get(PID) for p in t.iter(W+'p') if p.get(PID)] == list(STEPS)
    return t


def prepare(root):
    align_t3(root)
    align_t4(root)
    align_t5(root)
    align_t6(root)
    align_t78(root)
    by = state(root)
    if by is None:
        return False
    t = _carrier(by)
    if any(cap(c)=='QabliExhaustiveDivision' for c in t.iter(W+'tbl')):
        verify(root)
        return True
    rs = rows(t)
    assert [r['pid'] for r in rs] == list(STEPS)
    assert [r['n'] for r in rs] == list(range(1,20))
    profile = tuple(r['depth'] for r in rs)
    assert profile in (LEGACY, DEPTHS), ('unexpected original M0 geometry',profile)
    sample = deepcopy(next(r['tr'].findall(W+'tc')[1] for r in rs if r['depth']))
    for i,(r,d) in enumerate(zip(rs,DEPTHS,strict=True),start=1):
        tr = r['tr']
        cs = tr.findall(W+'tc')
        assert edges(cs[0]) == set()
        for rail in cs[1:-1]:
            assert not any(p.get(PID) for p in rail.iter(W+'p'))
            assert not any((p.text or '').strip() for p in rail.iter(W+'t'))
            tr.remove(rail)
        for j in range(d):
            rail = deepcopy(sample)
            width_cell(rail,175)
            borders(rail,{'right','bottom'} if j==d-1 and i in OPEN else {'right'})
            tr.insert(tr.index(cs[-1]),rail)
        width_cell(cs[-1],9706-175*d,span=4-d)
        borders(cs[-1],{'bottom'} if i in OPEN else set())
    for k in HEADS:
        _keep(by[k])
    # The following T2 fork is short, but the extra M0 page can leave
    # its opening connector at the foot of the preceding page. Keep its
    # warrant with the first line of both branches, not its entire proof.
    for p in next(by[T2_START].iterancestors(W+'tr')).iter(W+'p'):
        _keep(p)
    # LibreOffice can ignore keepNext across this nested table boundary.
    # Start T2 on a fresh page instead of divorcing its fork from the warrant
    # at the foot of the preceding page, exactly at the reviewed heading.
    pr = by['6C6F67F9'].find(W+'pPr')
    page_break = pr.findall(W+'pageBreakBefore')
    if not page_break:
        after = [i for i,n in enumerate(pr) if n.tag in
                 (W+'pStyle',W+'keepNext',W+'keepLines')]
        pr.insert(max(after,default=-1)+1,
                  pr.makeelement(W+'pageBreakBefore',{W+'val':'1'}))
    else:
        assert len(page_break)==1 and page_break[0].get(W+'val','1')=='1'
    return True


def verify(root):
    """Preserve both sibling branches, the nested reductio, and the root join."""
    check_t3(root)
    check_t4(root)
    check_t5(root)
    check_t6(root)
    check_t78(root)
    by = state(root)
    if by is None:
        return None
    t = _carrier(by)
    direct = rows(t)
    assert [r['n'] for r in direct] == [1,2,None,*range(10,20)]
    assert all(r['depth']==0 and not r['opening'] for r in direct)
    assert direct[1]['pid']==STEPS[1] and direct[3]['pid']==STEPS[9]
    carrier = direct[2]['tr']
    leaf = carrier.findall(W+'tc')[-1]
    components = leaf.findall(W+'tbl')
    assert [cap(c) for c in components] == [
        'QabliDivisionConnector','QabliExhaustiveDivision','QabliDivisionConnector']
    branch_cells = components[1].find(W+'tr').findall(W+'tc')
    assert len(branch_cells)==2
    profiles = ((STEPS[2:3],(1,),(True,)),(STEPS[3:9],(1,2,2,2,2,1),(True,True,False,False,False,False)))
    for cell, (ids,depths,openers) in zip(branch_cells,profiles,strict=True):
        nested, = cell.findall(W+'tbl')
        assert cap(nested)=='QabliDivisionBranchProof'
        rendered=rows(nested)
        assert tuple(r['pid'] for r in rendered)==ids
        assert tuple(r['depth'] for r in rendered)==depths
        assert tuple(r['opening'] for r in rendered)==openers
        for r,d,opening in zip(rendered,depths,openers,strict=True):
            cs=r['tr'].findall(W+'tc')
            assert edges(cs[0])==set()
            assert edges(cs[-1])==({'bottom'} if opening else set())
            assert [edges(c) for c in cs[1:-1]]==[{'right'}]*(d-1)+[
                {'right','bottom'} if opening else {'right'}]
    for k in HEADS:
        ks=by[k].findall(W+'pPr/'+W+'keepNext')
        assert len(ks)==1 and ks[0].get(W+'val','1')=='1', ('M0/T1/T2 heading orphan',k)
    br = by['6C6F67F9'].findall(W+'pPr/'+W+'pageBreakBefore')
    assert len(br)==1 and br[0].get(W+'val','1')=='1', 'T2 fork page break lost'
    for p in next(by[T2_START].iterancestors(W+'tr')).iter(W+'p'):
        ks = p.findall(W+'pPr/'+W+'keepNext')
        assert len(ks)==1 and ks[0].get(W+'val','1')=='1', 'T2 warrant detached'
    return {'status':'verified','division':STEPS[1],'branches':[3,4],'join':10,
            'nested_reductio':[5,8],'keep_next':list(HEADS),'t2_fresh_page':'6C6F67F9'}

# T3* uses one reductio. The availability of a coverage witness is examined
# before the two-resource counterexample; it is not a separate proof branch.
T3_STEPS = ('151C027C','6E9817E0','5BD8DB7E','29695900','498821E0',
            '06887628','3C297F99','1F10EAB9','67098263')
T3_GRID = (760,175,175,9356)
T3_LEGACY = tuple(zip((1,1,1,2,1,0,0,0,0),(True,False,False,True)+(False,)*5))
T3_LINEAR = ((1,True),)+((1,False),)*7+((0,False),)


def t3_rows(root, ledger):
    approved = set(T3_STEPS) & set(ledger)
    if not approved:
        return None
    assert approved == set(T3_STEPS), 'incomplete T3 proof approval'
    anchor, = [p for p in root.iter(W+'p') if p.get(PID)==T3_STEPS[0]]
    t = next(anchor.iterancestors(W+'tbl'))
    assert cap(t)=='QabliFitch' and t.getparent().tag==W+'body'
    assert tuple(int(n.get(W+'w')) for n in t.find(W+'tblGrid'))==T3_GRID
    assert not any(cap(n)=='QabliExhaustiveDivision' for n in t.iter(W+'tbl'))
    rs = rows(t)
    assert tuple(r['pid'] for r in rs)==T3_STEPS
    assert tuple(r['n'] for r in rs)==tuple(range(1,10))
    by = {p.get(PID):p for p in t.iter(W+'p') if p.get(PID)}
    version = [all([n.text or '' for n in by[k].iter(W+'t')]==ledger[k][v]
                   for k in T3_STEPS) for v in ('before','after')]
    assert sum(version)==1, 'mixed or unknown T3 proof text'
    return rs, version[1]


def align_t3(root):
    ledger = json.loads(LEDGER.read_text(encoding='utf-8'))['paragraphs']
    state = t3_rows(root,ledger)
    if not state or not state[1]:
        return
    rs = state[0]
    profile = tuple((r['depth'],r['opening']) for r in rs)
    if profile!=T3_LINEAR:
        assert profile==T3_LEGACY
        rail_template = deepcopy(rs[0]['tr'].findall(W+'tc')[1])
        for r,(depth,opening) in zip(rs,T3_LINEAR,strict=True):
            tr = r['tr']
            cs = tr.findall(W+'tc')
            for rail in cs[1:-1]:
                assert not any(p.get(PID) for p in rail.iter(W+'p'))
                assert not any((n.text or '').strip() for n in rail.iter(W+'t'))
                tr.remove(rail)
            if depth:
                rail = deepcopy(rail_template)
                width_cell(rail,175)
                borders(rail,{'right','bottom'} if opening else {'right'})
                tr.insert(tr.index(cs[-1]),rail)
            width_cell(cs[-1],9706-175*depth,span=3-depth)
            borders(cs[-1],{'bottom'} if opening else set())
    check_t3(root)


def check_t3(root):
    ledger = json.loads(LEDGER.read_text(encoding='utf-8'))['paragraphs']
    state = t3_rows(root,ledger)
    if not state or not state[1]:
        return
    assert tuple((r['depth'],r['opening']) for r in state[0])==T3_LINEAR
    for r,(depth,opening) in zip(state[0],T3_LINEAR,strict=True):
        cs = r['tr'].findall(W+'tc')
        assert edges(cs[0])==set()
        assert edges(cs[-1])==({'bottom'} if opening else set())
        assert [edges(c) for c in cs[1:-1]]==([{'right','bottom'} if opening else {'right'}] if depth else [])
        pr = cs[-1].find(W+'tcPr')
        assert pr.find(W+'tcW').get(W+'w')==str(9706-175*depth)
        assert pr.find(W+'gridSpan').get(W+'val')==str(3-depth)

# T4* retains one reductio; the offered witness's missing material is not
# a branch that proves the contrary.
T4_STEPS = ('6F2D56B0','39638D48','3B2FDA00','35CAF97C','46D1C876',
            '79043C77','3290AD1F','734E5CE5')
T4_GRID = (760,175,9531)
T4_LEGACY = ((1,True),(1,False),(1,False))+((0,False),)*5
T4_LINEAR = ((1,True),)+((1,False),)*6+((0,False),)


def t4_rows(root):
    ledger = json.loads(LEDGER.read_text(encoding='utf-8'))['paragraphs']
    active = set(T4_STEPS) & set(ledger)
    if not active:
        return None
    assert active == set(T4_STEPS), 'incomplete T4 proof approval'
    anchor, = [p for p in root.iter(W+'p') if p.get(PID)==T4_STEPS[0]]
    t = next(anchor.iterancestors(W+'tbl'))
    assert cap(t)=='QabliFitch' and t.getparent().tag==W+'body'
    assert tuple(int(n.get(W+'w')) for n in t.find(W+'tblGrid'))==T4_GRID
    assert not any(cap(n)=='QabliExhaustiveDivision' for n in t.iter(W+'tbl'))
    rs = rows(t)
    assert tuple(x['pid'] for x in rs)==T4_STEPS
    assert tuple(x['n'] for x in rs)==tuple(range(1,9))
    by = {p.get(PID):p for p in t.iter(W+'p') if p.get(PID)}
    version = [all([n.text or '' for n in by[k].iter(W+'t')]==ledger[k][v]
                   for k in T4_STEPS) for v in ('before','after')]
    assert sum(version)==1, 'mixed or unknown T4 proof text'
    return rs, version[1]


def align_t4(root):
    state = t4_rows(root)
    if not state or not state[1]:
        return
    rs = state[0]
    profile = tuple((r['depth'],r['opening']) for r in rs)
    if profile!=T4_LINEAR:
        assert profile==T4_LEGACY, ('unknown original T4 scope',profile)
        rail_template = deepcopy(rs[1]['tr'].findall(W+'tc')[1])
        first = rs[0]['tr'].findall(W+'tc')
        borders(first[1],{'right','bottom'})
        borders(first[-1],{'bottom'})
        for r in rs[3:7]:
            tr = r['tr']
            num,text = tr.findall(W+'tc')
            assert edges(num)==set() and edges(text)==set()
            rail = deepcopy(rail_template)
            width_cell(rail,175)
            borders(rail,{'right'})
            tr.insert(tr.index(text),rail)
            width_cell(text,9531,span=1)
    check_t4(root)


def check_t4(root):
    state = t4_rows(root)
    if not state or not state[1]:
        return
    assert tuple((r['depth'],r['opening']) for r in state[0])==T4_LINEAR
    for r,(depth,opening) in zip(state[0],T4_LINEAR,strict=True):
        cs = r['tr'].findall(W+'tc')
        assert edges(cs[0])==set()
        assert edges(cs[-1])==({'bottom'} if opening else set())
        assert [edges(c) for c in cs[1:-1]]==([{'right','bottom'} if opening else {'right'}] if depth else [])
        pr = cs[-1].find(W+'tcPr')
        assert pr.find(W+'tcW').get(W+'w')==str(9706-175*depth)
        sp = pr.find(W+'gridSpan')
        assert (1 if sp is None else int(sp.get(W+'val')))==2-depth


def published_m18_carrier(root, ledger):
    """M18 removes two empty legacy rail cells; match the new grid explicitly."""
    ids=('27C5FC23','71668562','0517E310','006E8401','2ACACDC4','4144A2E8','012A874C')
    if not set(ids) & ledger.keys():
        return None
    assert set(ids) <= ledger.keys()
    ps=[p for p in root.iter(W+'p') if p.get(PID) in ids]
    assert tuple(p.get(PID) for p in ps)==ids
    by=[n for n in ps if [t.text or '' for t in n.iter(W+'t')]==ledger[n.get(PID)]['after']]
    if not by:  # source immediately before the official M18 publication
        assert all([t.text or '' for t in p.iter(W+'t')]==ledger[p.get(PID)]['before'] for p in ps)
        return None
    assert len(by)==len(ids), 'mixed M18 wording'
    t=next(ps[0].iterancestors(W+'tbl'))
    assert t.getparent().tag==W+'body' and cap(t)=='QabliFitch'
    assert not any(cap(n)=='QabliExhaustiveDivision' for n in t.iter(W+'tbl'))
    assert tuple(int(n.get(W+'w')) for n in t.find(W+'tblGrid'))==(760,175,175,9356)
    rr=rows(t)
    assert tuple(r['pid'] for r in rr)==ids and tuple(r['n'] for r in rr)==tuple(range(1,8))
    assert tuple((r['depth'],r['opening']) for r in rr)==((1,True),)+((1,False),)*4+((0,False),)*2
    for i,r in enumerate(rr):
        tr=r['tr']
        assert tr.find(W+'trPr/'+W+'cantSplit') is not None
        cs=tr.findall(W+'tc')
        pr=cs[-1].find(W+'tcPr')
        assert pr.find(W+'tcW').get(W+'w')==('9531' if i<5 else '9706')
        assert pr.find(W+'gridSpan').get(W+'val')==('2' if i<5 else '3')
        assert edges(cs[0])==set() and edges(cs[-1])==({'bottom'} if i==0 else set())
        rail_edges=[edges(c) for c in cs[1:-1]]
        assert rail_edges==([{'right','bottom'}] if i==0 else [{'right'}] if i<5 else [])
    return t



def m21_carrier(root, ledger, *, apply=False):
    """Keep M21's one licensed assumption through its actual contradiction."""
    ids=('353BDA7D','5439BF61','466FE180','4D2ACF9B','7E6B3A8E','72B26433',
         '40BAFA3A','601E6D18','0A4C0C63','2283DD33')
    if not set(ids) & ledger.keys():
        return None,0
    assert set(ids) <= ledger.keys()
    ps=[p for p in root.iter(W+'p') if p.get(PID) in ids]
    assert tuple(p.get(PID) for p in ps)==ids
    versions=[all([n.text or '' for n in p.iter(W+'t')]==ledger[p.get(PID)][v]
                  for p in ps) for v in ('before','after')]
    assert sum(versions)==1,'mixed M21 wording'
    if not versions[1]:
        assert not apply,'old M21 wording in final layout'
        return None,0
    t=next(ps[0].iterancestors(W+'tbl'))
    assert cap(t)=='QabliFitch' and t.getparent().tag==W+'body'
    assert tuple(int(c.get(W+'w')) for c in t.find(W+'tblGrid'))==(760,175,9531)
    rr=rows(t)
    assert tuple(x['pid'] for x in rr)==ids and tuple(x['n'] for x in rr)==tuple(range(1,11))
    profile=tuple((x['depth'],x['opening']) for x in rr)
    legacy=((1,True),(1,False),(0,False),(1,True),(1,False),(1,True))+((0,False),)*4
    final=((1,True),)+((1,False),)*7+((0,False),)*2
    assert profile in (legacy,final) if apply else profile==final
    changed=0
    if profile==legacy:
        assert apply
        rail=rr[1]['tr'].findall(W+'tc')[1]
        assert edges(rail)=={'right'} and not any(q.get(PID) for q in rail.iter(W+'p'))
        for i in (2,6,7):
            tr=rr[i]['tr']
            num,body=tr.findall(W+'tc')
            tr.insert(tr.index(body),deepcopy(rail))
            width_cell(body,9531)
            changed+=1
        for i in (3,5):
            last=rr[i]['tr'].findall(W+'tc')[-1]
            assert edges(last)=={'bottom'}
            borders(last)
            changed+=1
    rs=rows(t)
    assert tuple((r['depth'],r['opening']) for r in rs)==final
    assert not any(cap(c)=='QabliExhaustiveDivision' for c in t.iter(W+'tbl'))
    for i,r in enumerate(rs):
        tr=r['tr']; cs=tr.findall(W+'tc')
        assert tr.find(W+'trPr/'+W+'cantSplit') is not None
        assert edges(cs[0])==set() and edges(cs[-1])==({'bottom'} if i==0 else set())
        assert [edges(c) for c in cs[1:-1]]==([{'right'}] if i<8 else [])
        pr=cs[-1].find(W+'tcPr')
        assert pr.find(W+'tcW').get(W+'w')==('9531' if i<8 else '9706')
        span=pr.find(W+'gridSpan')
        assert (1 if span is None else int(span.get(W+'val')))==(1 if i<8 else 2)
    return t,changed


def repair_m21_carrier(root):
    ledger=json.loads(LEDGER.read_text(encoding='utf-8'))['paragraphs']
    return m21_carrier(root,ledger,apply=True)[1]



def published_section_three_linears(root):
    """Protect exact published linear carriers on replay."""
    ledger = json.loads(LEDGER.read_text(encoding='utf-8'))['paragraphs']
    result = set()
    for current, verify_one in ((t3_rows(root,ledger),check_t3),(t4_rows(root),check_t4),(t5_rows(root),check_t5),(t6_rows(root),check_t6)):
        if current is None or not current[1]:
            continue
        verify_one(root)
        result.add(next(current[0][0]['tr'].iterancestors(W+'tbl')))
    for table in t78_state(root):
        if table[1]:
            check_t78_one(*table)
            result.add(next(table[0][0]['tr'].iterancestors(W+'tbl')))
    m18=published_m18_carrier(root,ledger)
    if m18 is not None:
        result.add(m18)
    m21,_=m21_carrier(root,ledger)
    if m21 is not None:
        result.add(m21)
    return result


# T5* classifies four kinds of support; no case graphic is licensed.
T5_STEPS = ('4DBF5D52', '416BF791', '66055B47', '768B9851', '645F6059', '3A00192A', '30D22A23', '09A75E4E', '74D984CA')
T5_GRID = (760,175,9531)
T5_LEGACY = ((1,True),)+((1,False),)*6+((0,False),)*2
T5_LINEAR = ((1,True),)+((1,False),)*7+((0,False),)


def t5_rows(root):
    ledger = json.loads(LEDGER.read_text(encoding='utf-8'))['paragraphs']
    active = set(T5_STEPS) & set(ledger)
    if not active:
        return None
    assert active == set(T5_STEPS), 'incomplete T5 proof approval'
    anchor, = [p for p in root.iter(W+'p') if p.get(PID)==T5_STEPS[0]]
    t = next(anchor.iterancestors(W+'tbl'))
    assert cap(t)=='QabliFitch' and t.getparent().tag==W+'body'
    assert tuple(int(n.get(W+'w')) for n in t.find(W+'tblGrid'))==T5_GRID
    assert not any(cap(n)=='QabliExhaustiveDivision' for n in t.iter(W+'tbl'))
    rs = rows(t)
    assert tuple(x['pid'] for x in rs)==T5_STEPS
    assert tuple(x['n'] for x in rs)==tuple(range(1,10))
    by = {p.get(PID):p for p in t.iter(W+'p') if p.get(PID)}
    version = [all([n.text or '' for n in by[k].iter(W+'t')]==ledger[k][v]
                   for k in T5_STEPS) for v in ('before','after')]
    assert sum(version)==1, 'mixed or unknown T5 proof text'
    return rs, version[1]


def align_t5(root):
    state = t5_rows(root)
    if not state or not state[1]:
        return
    rs = state[0]
    profile = tuple((r['depth'],r['opening']) for r in rs)
    if profile!=T5_LINEAR:
        assert profile==T5_LEGACY, ('unknown original T5 scope',profile)
        rail_template = deepcopy(rs[1]['tr'].findall(W+'tc')[1])
        first = rs[0]['tr'].findall(W+'tc')
        borders(first[1],{'right','bottom'})
        borders(first[-1],{'bottom'})
        for r in rs[7:8]:
            tr = r['tr']
            num,text = tr.findall(W+'tc')
            assert edges(num)==set() and edges(text)==set()
            rail = deepcopy(rail_template)
            width_cell(rail,175)
            borders(rail,{'right'})
            tr.insert(tr.index(text),rail)
            width_cell(text,9531,span=1)
    check_t5(root)


def check_t5(root):
    state = t5_rows(root)
    if not state or not state[1]:
        return
    assert tuple((r['depth'],r['opening']) for r in state[0])==T5_LINEAR
    for r,(depth,opening) in zip(state[0],T5_LINEAR,strict=True):
        cs = r['tr'].findall(W+'tc')
        assert edges(cs[0])==set()
        assert edges(cs[-1])==({'bottom'} if opening else set())
        assert [edges(c) for c in cs[1:-1]]==([{'right','bottom'} if opening else {'right'}] if depth else [])
        pr = cs[-1].find(W+'tcPr')
        assert pr.find(W+'tcW').get(W+'w')==str(9706-175*depth)
        sp = pr.find(W+'gridSpan')
        assert (1 if sp is None else int(sp.get(W+'val')))==2-depth


# T6* has one temporary counterassumption; step 8 discharges it.
T6_STEPS = ('608E8DAD', '57DE180A', '7E4D0A93', '6C9BAC86', '2B368C17', '66A90820', '7DA98F2F', '6CE6FCED', '7481FDDD')
T6_GRID = (760,175,9531)
T6_LINEAR = ((1,True),)+((1,False),)*6+((0,False),)*2

def t6_rows(root):
    ledger = json.loads(LEDGER.read_text(encoding='utf-8'))['paragraphs']
    active = set(T6_STEPS) & set(ledger)
    if not active:
        return None
    assert active == set(T6_STEPS), 'incomplete T6 proof approval'
    anchor, = [p for p in root.iter(W+'p') if p.get(PID)==T6_STEPS[0]]
    t = next(anchor.iterancestors(W+'tbl'))
    assert cap(t)=='QabliFitch' and t.getparent().tag==W+'body'
    assert tuple(int(n.get(W+'w')) for n in t.find(W+'tblGrid'))==T6_GRID
    assert not any(cap(n)=='QabliExhaustiveDivision' for n in t.iter(W+'tbl'))
    rs = rows(t)
    assert tuple(x['pid'] for x in rs)==T6_STEPS
    assert tuple(x['n'] for x in rs)==tuple(range(1,10))
    by = {p.get(PID):p for p in t.iter(W+'p') if p.get(PID)}
    version = [all([n.text or '' for n in by[k].iter(W+'t')]==ledger[k][v]
                   for k in T6_STEPS) for v in ('before','after')]
    assert sum(version)==1, 'mixed or unknown T6 proof text'
    return rs, version[1]


def align_t6(root):
    state = t6_rows(root)
    if not state or not state[1]:
        return
    first = state[0][0]['tr'].findall(W+'tc')
    assert edges(first[1]) in ({'right'}, {'right','bottom'})
    borders(first[1],{'right','bottom'})
    check_t6(root)


def check_t6(root):
    state = t6_rows(root)
    if not state or not state[1]:
        return
    assert tuple((r['depth'],r['opening']) for r in state[0])==T6_LINEAR
    for r,(depth,opening) in zip(state[0],T6_LINEAR,strict=True):
        cs = r['tr'].findall(W+'tc')
        assert edges(cs[0])==set()
        assert edges(cs[-1])==({'bottom'} if opening else set())
        assert [edges(c) for c in cs[1:-1]]==([{'right','bottom'} if opening else {'right'}] if depth else [])
        pr = cs[-1].find(W+'tcPr')
        assert pr.find(W+'tcW').get(W+'w')==str(9706-175*depth)
        sp = pr.find(W+'gridSpan')
        assert (1 if sp is None else int(sp.get(W+'val')))==2-depth


# T7* is one reductio. T8* is a direct test, with its local contrast in one row.
T7_IDS = ('0E365DE3', '56BC74E0', '16DCA40C', '298E1EB4', '4C3C97A9', '4B93180B', '650E3C2E', '6E2796E9')
T8_IDS = ('7B6F4074', '76089F31', '43D02126', '22947C82', '35794891', '08E1A524', '53890DF9', '4BE9F6A1')

T78_SPECS = (
    (T7_IDS, (760,175,175,9356), ((1,True),(1,False),(2,True),(2,True),(2,True),(2,False),(1,False),(0,False)),
     ((1,True),)+((1,False),)*5+((0,False),)*2),
    (T8_IDS, (760,175,9531), ((1,True),)+((1,False),)*4+((0,False),)*3,
     ((0,False),)*8),
)


def t78_state(root):
    ledger = json.loads(LEDGER.read_text(encoding='utf-8'))['paragraphs']
    for ids, grid, old, new in T78_SPECS:
        active = set(ids)&ledger.keys()
        if not active:
            continue
        assert active==set(ids), 'incomplete T7/T8 profile release'
        anchor, = [p for p in root.iter(W+'p') if p.get(PID)==ids[0]]
        table = next(anchor.iterancestors(W+'tbl'))
        assert cap(table)=='QabliFitch' and table.getparent().tag==W+'body'
        assert tuple(int(n.get(W+'w')) for n in table.find(W+'tblGrid'))==grid
        assert not any(cap(n)=='QabliExhaustiveDivision' for n in table.iter(W+'tbl'))
        rr=rows(table)
        assert tuple(r['pid'] for r in rr)==ids
        assert tuple(r['n'] for r in rr)==tuple(range(1,9))
        by={p.get(PID):p for p in table.iter(W+'p') if p.get(PID)}
        ver=[all([n.text or '' for n in by[k].iter(W+'t')]==ledger[k][key]
                 for k in ids) for key in ('before','after')]
        assert sum(ver)==1, ('mixed or unknown T7/T8 proof text',ids[0])
        yield rr,ver[1],grid,old,new


def check_t78_one(rr,active,grid,old,new):
    if not active:
        return
    assert tuple((r['depth'],r['opening']) for r in rr)==new
    for r,(depth,opening) in zip(rr,new,strict=True):
        cs=r['tr'].findall(W+'tc')
        assert edges(cs[0])==set()
        assert edges(cs[-1])==({'bottom'} if opening else set())
        assert [edges(c) for c in cs[1:-1]]==([{'right','bottom'} if opening else {'right'}] if depth else [])
        pr=cs[-1].find(W+'tcPr')
        assert pr.find(W+'tcW').get(W+'w')==str(sum(grid[1:])-175*depth)
        sp=pr.find(W+'gridSpan')
        assert (1 if sp is None else int(sp.get(W+'val')))==len(grid)-1-depth


def align_t78(root):
    for rr,active,grid,old,new in t78_state(root):
        if not active:
            continue
        current=tuple((r['depth'],r['opening']) for r in rr)
        if current!=new:
            assert current==old, (rr[0]['pid'],current)
            for r,(depth,opening) in zip(rr,new,strict=True):
                tr=r['tr']; cs=tr.findall(W+'tc'); text=cs[-1]
                for i, rail in enumerate(cs[1:-1]):
                    assert not any(p.get(PID) for p in rail.iter(W+'p'))
                    assert not any((n.text or '').strip() for n in rail.iter(W+'t'))
                    if i>=depth:
                        tr.remove(rail)
                    else:
                        borders(rail,{'right','bottom'} if opening else {'right'})
                width_cell(text,sum(grid[1:])-175*depth,span=len(grid)-1-depth)
                borders(text,{'bottom'} if opening else set())
        else:
            # Strengthen the opening join if late restoration already has target depths.
            for r,(d,opening) in zip(rr,new,strict=True):
                if opening:
                    cs=r['tr'].findall(W+'tc')
                    borders(cs[1],{'right','bottom'})
        # Reparse after mutation: the row dictionaries cache the former depths.
    check_t78(root)


def check_t78(root):
    for state in t78_state(root):
        check_t78_one(*state)
