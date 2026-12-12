#!/usr/bin/env python3
from __future__ import annotations
from copy import deepcopy,copy
from pathlib import Path
from zipfile import ZipFile,ZIP_DEFLATED
from lxml import etree as ET
import argparse,hashlib,importlib.util,json,re

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("qf",HERE/"apply_qabli_fitch_format.py")
qf=importlib.util.module_from_spec(spec);spec.loader.exec_module(qf)
W=qf.W;W14=qf.W14;M=qf.M;NS=qf.NS
q=qf.q;qw=qf.qw
START_PID="2533AD67"     # chapter one / proposition chapter start
END_PID="7B4EF168"       # first new central proposition after q24
SECTIONS=[
("القضية 2","6A83B5B5"),("القضية 2.5","664C52E6"),("القضية 3","40916570"),("القضية 4","51048D67"),
("القضية 5","3F887828"),("القضية 6","1F9F01CE"),("القضية 7","5CAADBD4"),("القضية 7.4","55C030DE"),
("القضية 7.5","4AAB3B36"),("القضية 7.6","61B2F3A5"),("القضية 8","0582B9DE"),("القضية 8.5","4313AB85"),
("القضية 8.7","71CE1829"),("القضية 8.8","57770FF0"),("القضية 9","3235543E"),("القضية 10","2CF5F24B"),
("القضية 11","322C0953"),("القضية 12","6912DBC3"),("القضية 13","69BD7EF4"),("القضية 14","2358BDB0"),
("القضية 15","6B5AFD04"),("القضية 16","0506053C"),("القضية 17","231D8F82"),("القضية 18","1F9F2BB2"),
("القضية 19","1C0B65F6"),("القضية 20","4835E0D8"),("القضية 21","03CF6566"),("القضية 22","14312C8C"),
("القضية 23","32487BE4"),("القضية 23 القسم الثالث","494187D7"),("القضية 23 القسم الرابع","0CC04AF9"),
("القضية 23 القسم الخامس","2E9AFB5B"),("القضية 24","24448206"),
]
LOCAL_MANUAL={
"11798560":[],
"35671848":[[65,69],[67,68],[68,69]],
"67675154":[[4,5],[8,10],[11,34],[15,23],[19,23],[21,22],[22,23],[25,34]],
"73625280":[],
"0B7C8CC6":[[7,8],[10,16],[12,16]],
"050ECFB2":[],
"1C4D79AA":[[1,6],[3,6],[12,16]],
"42C333AF":[[1,8],[5,8]],
"139AB437":[[6,20],[16,20],[26,29]],
"3DBC2695":[[1,6],[6,11],[11,15]],
"40FD917F":[[1,5]],
"714F7D0B":[],
"625C1CFB":[[1,5],[5,9]],
"66718BF8":[[3,17],[17,18]],
"7F7C4E24":[[3,8]],
"4559DBB6":[[11,14]],
"6955BD56":[],
"5C75E248":[[2,6]],
"3921F189":[[1,11],[11,23],[23,36],[30,36]],
"00BB6384":[[1,3],[10,14],[15,19],[27,32],[33,39],[40,45],[46,52]],
"4166B82A":[[5,11],[13,20],[21,27],[28,33],[34,40],[41,47],[48,54]],
"791270BD":[[1,8],[4,8],[6,7],[7,8],[9,13],[11,12],[12,13]],
"5870EBEF":[[15,22],[18,22],[20,22]],
"1B3602F3":[[23,27]],
"7FCD3E81":[[30,35],[33,34],[34,35]],
"44A43495":[[36,40],[39,40],[40,42]],
"67A5C9D3":[[44,48],[46,47],[47,48],[49,53],[51,52],[52,53]],
"4A0300E1":[[54,59],[56,57],[57,59]],
"3C9B9B3D":[[60,64],[62,63],[63,64]],
"641D163F":[[70,76],[72,76],[74,75],[75,76]],
"16394D9D":[[77,79],[79,80],[80,82]],
"12B906CB":[],
"29369F20":[],
"7F0A8452":[[1,6]],
"1548CE43":[[8,13],[14,27],[18,26]],
"1836405E":[[1,14],[6,7],[7,8],[8,9],[15,22],[17,18],[18,22],[20,21],[21,22],[23,27],[25,26],[26,27],[28,32],[30,31],[31,32],[33,39],[35,36],[37,38],[38,39],[41,42],[44,48],[46,47],[47,48],[49,53],[51,52],[52,53]],
"0D095815":[],
"080F98D9":[],
"552737F1":[],
"33A535B6":[],
"60550AC3":[],
"38CD8EB7":[],
"070694B9":[],
"55E0AC35":[],
"5603A051":[],
"273D7F5B":[[5,6],[6,7],[11,12],[21,25],[23,24],[24,25],[26,30],[28,29],[29,30],[31,34],[32,33],[33,34],[37,38],[38,39]],
"0F3025AA":[[6,7],[8,12],[10,11],[11,12],[13,18],[15,16],[16,18],[23,24],[24,32],[27,29],[29,32],[36,39],[37,38]],
"3B4F8AB1":[[8,13],[10,11],[11,13],[14,20],[20,25],[22,23],[23,25],[26,33],[33,39]],
"4C53E96B":[[3,8],[5,8],[9,13],[11,13],[14,16],[16,18],[18,21],[20,21],[22,30],[24,25]],
"61BDB820":[[1,5],[5,8],[9,12],[13,18],[18,21],[22,23],[27,30]],
"18BEB0BA":[[8,19],[14,19],[20,25],[22,23],[23,25],[26,34],[31,34]],
"46886E9C":[[3,8],[10,29],[13,28],[15,16],[16,17],[18,28],[23,28],[25,26],[26,28]],
"20FB14D5":[[5,6],[6,13],[8,9],[9,13],[16,21],[21,26],[23,25]],
"164A4079":[[3,4],[4,16],[6,7],[7,8],[8,16],[9,16],[13,15]],
"4B557B64":[[3,8],[9,13],[15,20],[21,26],[27,31],[32,36],[35,36],[37,42],[43,49],[45,48],[46,47],[47,48],[50,56],[55,56],[57,62],[60,62],[63,68],[66,68]],
"5DC75121":[],
"5F5EC324":[[5,6],[6,13],[7,10],[10,13],[14,20],[16,17],[17,20],[18,19],[19,20],[21,25],[26,30],[31,35],[36,39]],
"2B4C81C8":[[5,9],[10,13],[14,17]],
"3F0D5F55":[[23,32],[29,32]],
"64A4D37E":[[4,8],[9,16],[22,25]]
}
LOCAL_ROOT_OVERRIDES={
"67675154":{1},
"0B7C8CC6":{1},
"050ECFB2":{1},
"1C4D79AA":{7},
"714F7D0B":{1},
"66718BF8":{1},
"7F7C4E24":{1,4},
"6955BD56":{15},
"4166B82A":{1},
"29369F20":{1,2,3},
"273D7F5B":{1,8,35},
"0F3025AA":{1,28,33},
"3B4F8AB1":{1},
"4C53E96B":{1},
"61BDB820":{25},
"18BEB0BA":{1},
"46886E9C":{1},
"20FB14D5":{1},
"164A4079":{1},
"4B557B64":{1},
"5F5EC324":{1},
"2B4C81C8":{1},
"3F0D5F55":{18},
"64A4D37E":{1,3}
}
LATE_MANUAL={"66786924":[[51,58],[58,62],[62,66],[66,70],[70,74],[74,78],[78,81],[81,84]],"2F34A532":[[2,16],[4,5],[17,18]],"4A46737A":[[9,13],[14,25],[26,30],[31,35],[36,40],[41,45],[46,50],[51,55],[56,60],[61,66],[67,71]],"03646D55":[[5,9],[10,14],[14,19],[19,22],[23,27]],"094847DC":[[15,19],[20,24],[25,29],[30,38],[38,42],[43,49]],"060E9F40":[],"2DB8473A":[[28,29]],"52B634CB":[[22,50],[24,30],[31,35],[37,42]],"56A7AD41":[[56,63],[66,74],[75,83]],"076B2736":[[88,94],[96,100],[102,107],[104,107]],"2F2A57FE":[[109,114],[117,121],[123,127],[129,133],[135,139],[141,146],[149,154],[156,160],[162,166]],"07AEB016":[[27,49],[41,45],[45,49]],"7A8B1F5E":[[22,31],[24,27],[27,31],[32,52],[34,46],[46,52],[52,61],[61,68],[68,75],[75,81],[81,84],[84,87],[87,90],[90,96],[96,104],[104,109],[109,114],[114,120],[120,125],[125,130],[130,137],[131,132],[134,136],[137,142],[142,149],[155,160],[160,166],[183,190],[188,189],[189,190]],"62FD62F6":[[9,15],[15,21],[21,27],[27,32],[32,38],[38,44],[44,49],[49,54],[54,59],[59,64],[64,69],[69,75],[75,80],[80,86],[86,92],[92,98],[98,104],[104,109],[109,114],[114,119],[119,124]],"5DF73B3C":[[9,15],[15,21],[21,27],[27,32],[32,38],[38,44],[44,49],[49,54],[54,59],[59,64],[64,69],[69,75],[75,80],[80,86],[86,92],[92,98],[98,104],[104,109],[109,114],[114,119],[119,124]],"09D56C60":[[71,81],[81,87]]}
LOCAL_MANUAL.update(LATE_MANUAL)
LATE_ROOT_OVERRIDES={
"66786924":{56,57,60,61,64,65,68,69,72,73,76,77,79},
"4A46737A":{5,11,12,16,17,28,29,33,34,38,39,43,44,48,49,53,54,58,59,63,64,69,70},
"03646D55":{7,8},
"094847DC":{32,33,35,36,40,41},
"060E9F40":{29,30},
"56A7AD41":{68,69,77,78},
"076B2736":{91,92,98,99},
"2F2A57FE":{111,119,120,125,126,131,132,137,138,143,144,151,152,158,159,164,165},
"07AEB016":{29,31,32,33,35,37,39,40,43},
"7A8B1F5E":{2,12,13,29,30,38,48,49,55,63,66,70,71,73,77,92,93,98,99,101,106,107,111,112,117,118,122,123,127,128,139,140,144,145,157,162,163,164},
"5DF73B3C":{30,34,35,40,46,47,51,52,57,61,62,66,71,77,78,82,84,88,89,100,102,106},
"09D56C60":{73,74,77,83,84},
}
for _k,_v in LATE_ROOT_OVERRIDES.items(): LOCAL_ROOT_OVERRIDES.setdefault(_k,set()).update(_v)
ANALYSIS_NUMBER_OVERRIDE={"6F41AD3D":34}
for k,v in LOCAL_MANUAL.items():qf.MANUAL[k]=list(v);qf.MANUAL_AUTHORITATIVE.add(k)
for k,v in LOCAL_ROOT_OVERRIDES.items():qf.ROOT_OVERRIDES.setdefault(k,set()).update(v)

def pid(p):return p.get(q(W14,'paraId'))
def text_of(x):return ''.join((e.text or '') for e in x.iter() if e.tag in (qw('t'),q(M,'t')))
def has_pid(x,k):return any(pid(p)==k for p in x.iter(qw('p')))
def top_index(body,k):
    for i,x in enumerate(body):
        if has_pid(x,k):return i
    raise ValueError(f'missing anchor {k}')
def caption(tbl):
    e=tbl.find('./w:tblPr/w:tblCaption',NS)
    return e.get(qw('val')) if e is not None else ''
def is_fitch(tbl):return 'Fitch' in caption(tbl)
def restore_prefix(p,prefix):
    if not prefix or text_of(p).startswith(prefix):return
    r=ET.Element(qw('r'))
    first=p.find(qw('r'))
    if first is not None and first.find(qw('rPr')) is not None:r.append(deepcopy(first.find(qw('rPr'))))
    t=ET.SubElement(r,qw('t'));t.text=prefix;t.set('{http://www.w3.org/XML/1998/namespace}space','preserve')
    p.insert(1 if p.find(qw('pPr')) is not None else 0,r)
def unwrap_fitch_in_range(root):
    body=root.find(qw('body'));start=top_index(body,START_PID);end=top_index(body,END_PID)
    n=0
    for tbl in list(root.iter(qw('tbl'))):
        if not is_fitch(tbl):continue
        ps=[p for p in tbl.iter(qw('p')) if pid(p)]
        if not ps:continue
        ids={pid(p) for p in ps}
        inrange=False
        for x in list(body)[start:end]:
            if any(pid(p) in ids for p in x.iter(qw('p'))):inrange=True;break
        # Tables themselves occupy top-level slots; use descendant target ids to decide by known anchors/order.
        if not inrange:
            allids=[pid(p) for p in root.iter(qw('p')) if pid(p)]
            try:positions=[allids.index(k) for k in ids if k in allids]
            except ValueError:positions=[]
            if positions:
                sp=allids.index(START_PID);ep=allids.index(END_PID);inrange=any(sp<=z<ep for z in positions)
        if not inrange:continue
        parent=tbl.getparent();at=parent.index(tbl);out=[]
        for tr in tbl.findall(qw('tr')):
            cells=tr.findall(qw('tc'))
            if not cells:continue
            src=[p for p in tr.iter(qw('p')) if pid(p)]
            if not src:
                continue
            prefix=''
            if len(cells)>=2:
                prefix=''.join(text_of(z) for z in cells[0].iter(qw('p')))
            if len(src)==1:
                p=src[0]
                p.getparent().remove(p)
                restore_prefix(p,prefix)
                out.append(p)
                continue
            # Multi-paragraph visual rows in the current manuscript are not
            # flat Fitch rows.  They wrap a protected exhaustive-division
            # block whose source paragraphs live inside nested tables.  Move
            # those nested tables intact and discard only the outer Fitch
            # carrier; flattening the paragraphs would destroy branch
            # geometry even though their visible text stayed unchanged.
            content=cells[-1]
            direct=[p for p in content.findall(qw('p')) if pid(p)]
            nested=content.findall(qw('tbl'))
            nested_ids={pid(p) for t in nested for p in t.iter(qw('p')) if pid(p)}
            source_ids={pid(p) for p in src}
            if direct or not nested or nested_ids!=source_ids or prefix.strip():
                raise ValueError(
                    f'cannot losslessly unwrap grouped Fitch row: '
                    f'source paragraphs={len(src)} caption={caption(tbl)!r} '
                    f'direct={len(direct)} nested={len(nested)}')
            for block in list(nested):
                content.remove(block)
                out.append(block)
        parent.remove(tbl)
        for p in out:parent.insert(at,p);at+=1
        n+=1
    return n
def clear_bold(p):
    # Force regular weight directly on every visible proof run.  Removing a
    # direct bold property is insufficient because paragraph/character styles
    # can still inherit bold.
    for r in p.iter(qw('r')):
        rp=r.find(qw('rPr'))
        if rp is None:
            rp=ET.Element(qw('rPr'));r.insert(0,rp)
        for tag in ('b','bCs'):
            e=rp.find(qw(tag))
            if e is None:e=ET.SubElement(rp,qw(tag))
            e.set(qw('val'),'0')
def set_p_format(p,depth,start_scope,end_scope):
    pr=p.find(qw('pPr'))
    if pr is None:pr=ET.Element(qw('pPr'));p.insert(0,pr)
    if pr.find(qw('bidi')) is None:ET.SubElement(pr,qw('bidi'))
    jc=pr.find(qw('jc'))
    if jc is None:jc=ET.SubElement(pr,qw('jc'))
    jc.set(qw('val'),'right')
    ind=pr.find(qw('ind'))
    if ind is None:ind=ET.SubElement(pr,qw('ind'))
    ind.set(qw('right'),str(depth*300));ind.set(qw('left'),'0')
    sp=pr.find(qw('spacing'))
    if sp is None:sp=ET.SubElement(pr,qw('spacing'))
    sp.set(qw('before'),'0');sp.set(qw('after'),'0');sp.set(qw('line'),'280');sp.set(qw('lineRule'),'auto')
    bd=pr.find(qw('pBdr'))
    if bd is not None:pr.remove(bd)
    if depth>0:
        # Traditional inline Fitch: a vertical scope rail for the subproof and
        # one horizontal rule under the opening assumption only. Never close
        # the paragraph into a rectangle.
        bd=ET.SubElement(pr,qw('pBdr'))
        right=ET.SubElement(bd,qw('right'))
        right.set(qw('val'),'single');right.set(qw('sz'),'4')
        right.set(qw('space'),'7');right.set(qw('color'),'777777')
        if start_scope:
            bottom=ET.SubElement(bd,qw('bottom'))
            bottom.set(qw('val'),'single');bottom.set(qw('sz'),'4')
            bottom.set(qw('space'),'2');bottom.set(qw('color'),'777777')
def numbered(p):return qf.step_num(text_of(p)) is not None
def groups(body,start,end):
    """Build semantic proof groups without flattening protected divisions.

    Exhaustive-division tables and their connector tables are layout carriers,
    not semantic breaks.  Their numbered source paragraphs therefore
    participate in the surrounding proof sequence for scope inference while
    the native table geometry remains untouched in Word.
    """
    out=[];g=[]
    def flush():
        nonlocal g
        if g:out.append(g);g=[]
    for x in list(body)[start:end]:
        ps=None
        if x.tag==qw('p'):
            ps=[x]
        elif x.tag==qw('tbl'):
            cv=caption(x)
            if 'DivisionConnector' in cv:
                continue
            if 'ExhaustiveDivision' in cv:
                ps=[p for p in x.iter(qw('p')) if numbered(p)]
            else:
                flush();continue
        else:
            flush();continue
        if not ps:
            if x.tag==qw('p'):flush()
            continue
        for p in ps:
            if not numbered(p):
                flush();continue
            n=qf.step_num(text_of(p))
            if g and n!=qf.step_num(text_of(g[-1]))+1:
                flush()
            g.append(p)
    flush()
    return out

def repair_chapter_scope_map(lines,intervals,meta):
    """Repair paragraph-level scope nesting before any Word borders are drawn.

    A parent temporary assumption may not terminate merely because a case branch
    starts underneath a partition that is already inside that parent.  Also,
    assumptions whose entire discharge is internal to one source paragraph do
    not receive a fake one-line paragraph rail.
    """
    candidates={c['n']:c for c in meta.get('candidates',[])}
    suppressed=[]
    kept=[]
    for a,b in intervals:
        kind=candidates.get(a,{}).get('kind')
        if b<=a+1 and kind in ('strong','local'):
            suppressed.append((a,b))
            continue
        kept.append((a,b))
    intervals=kept
    repairs=[]
    changed=True
    while changed:
        changed=False
        bypart={}
        for c in meta.get('candidates',[]):
            if c.get('kind')=='branch' and c.get('partition') is not None:
                bypart.setdefault(c['partition'],[]).append(c['n'])
        for p,starts in bypart.items():
            child_spans=[(a,b) for a,b in intervals if a in starts]
            if not child_spans:
                continue
            child_end=max(b for a,b in child_spans)
            out=[]
            for a,b in intervals:
                nb=b
                if a<p<b and b<child_end:
                    nb=child_end
                    repairs.append({'parent_start':a,'partition':p,'old_end':b,'new_end':nb})
                    changed=True
                out.append((a,nb))
            intervals=out
    intervals=sorted(dict.fromkeys(intervals),key=lambda z:(z[0],-z[1]))
    crossing=[]
    for i,(a,b) in enumerate(intervals):
        for c,d in intervals[i+1:]:
            if qf.interval_cross(a,b,c,d):
                crossing.append(((a,b),(c,d)))
    violations=[]
    bypart={}
    for c in meta.get('candidates',[]):
        if c.get('kind')=='branch' and c.get('partition') is not None:
            bypart.setdefault(c['partition'],[]).append(c['n'])
    for p,starts in bypart.items():
        child_spans=[(a,b) for a,b in intervals if a in starts]
        if not child_spans:
            continue
        child_end=max(b for a,b in child_spans)
        for a,b in intervals:
            if a<p<b and b<child_end:
                violations.append({'parent_start':a,'partition':p,'parent_end':b,'required_end':child_end})
    meta=dict(meta)
    meta['crossing']=crossing
    meta['inline_scopes_suppressed']=[list(x) for x in suppressed]
    meta['nesting_repairs']=repairs
    meta['continuity_violations']=violations
    meta['scope_map_verified']=not crossing and not violations
    return intervals,meta

def main():
    ap=argparse.ArgumentParser();ap.add_argument('input',type=Path);ap.add_argument('output',type=Path);ap.add_argument('--audit',type=Path,required=True);args=ap.parse_args()
    with ZipFile(args.input) as z:raw=z.read('word/document.xml')
    root=ET.fromstring(raw)
    # analysis-only q9 duplicate-number correction
    orig=qf.step_num;ov={}
    for p in root.iter(qw('p')):
        if pid(p) in ANALYSIS_NUMBER_OVERRIDE:ov[text_of(p)]=ANALYSIS_NUMBER_OVERRIDE[pid(p)]
    qf.step_num=lambda s:ov.get(s,orig(s))
    removed=unwrap_fitch_in_range(root)
    body=root.find(qw('body'));start=top_index(body,START_PID);end=top_index(body,END_PID)
    before=[(pid(p),text_of(p)) for x in list(body)[start:end] for p in x.iter(qw('p')) if pid(p)]
    audit=[];unresolved=crossing=scope_violations=0
    nesting_repairs=inline_scopes_suppressed=0
    scope_start_pids=[];scope_member_pids=[]
    definition_proofs=[]
    for x in list(body)[start:end]:
        if x.tag!=qw('p') or numbered(x): continue
        t=text_of(x).strip()
        nt=qf.norm(t)
        is_definition=(t.startswith("ت") or t.startswith("تعريف ") or t.startswith("التعريف "))
        has_proof=("إثباته:" in t or "اثباته:" in nt or "وبرهانه" in t or "لنفرض" in t or "لنفترض" in t)
        if is_definition and has_proof:
            set_p_format(x,0,False,False);clear_bold(x);qf.apply_font(x)
            definition_proofs.append(pid(x))
    for g in groups(body,start,end):
        lines=[]
        for p in g:
            s=text_of(p)
            lines.append({'n':qf.step_num(s),'text':s,'partition':qf.is_partition(s),'p':p})
        intervals,meta=qf.infer_scopes(lines,pid(g[0]) or '')
        intervals,meta=repair_chapter_scope_map(lines,intervals,meta)
        unresolved+=len(meta['unresolved']);crossing+=len(meta['crossing'])
        scope_violations+=len(meta.get('continuity_violations',[]))
        nesting_repairs+=len(meta.get('nesting_repairs',[]))
        inline_scopes_suppressed+=len(meta.get('inline_scopes_suppressed',[]))
        starts={a for a,b in intervals};ends={b-1 for a,b in intervals}
        for p in g:
            n=qf.step_num(text_of(p))
            active=[(a,b) for a,b in intervals if a<=n<b]
            in_scope=bool(active);opens_scope=n in starts
            set_p_format(p,len(active),opens_scope,n in ends);clear_bold(p);qf.apply_font(p)
            if in_scope and pid(p):scope_member_pids.append(pid(p))
            if opens_scope and pid(p):scope_start_pids.append(pid(p))
        audit.append({
            'first_anchor':pid(g[0]),'steps':len(g),'intervals':intervals,'scope_meta':meta,
            'diagnostic_lines':[{'n':qf.step_num(text_of(p)),'pid':pid(p),'text':text_of(p)} for p in g]
        })
    # Final canonical pass over every numbered proof paragraph in the protected
    # chapter range. Some isolated numbered lines are intentionally outside a
    # consecutive Fitch group; they still must be RTL/right and explicitly
    # regular weight. Preserve any scope border/indent already assigned above.
    canonical_numbered=0
    for x in list(body)[start:end]:
        for p in x.iter(qw('p')):
            if not numbered(p): continue
            pr=p.find(qw('pPr'))
            if pr is None:pr=ET.Element(qw('pPr'));p.insert(0,pr)
            if pr.find(qw('bidi')) is None:ET.SubElement(pr,qw('bidi'))
            jc=pr.find(qw('jc'))
            if jc is None:jc=ET.SubElement(pr,qw('jc'))
            jc.set(qw('val'),'right')
            clear_bold(p);qf.apply_font(p)
            canonical_numbered+=1
    after=[(pid(p),text_of(p)) for x in list(body)[start:end] for p in x.iter(qw('p')) if pid(p)]
    if before!=after:raise ValueError('visible text or paragraph order changed')
    if unresolved or crossing or scope_violations:
        args.audit.parent.mkdir(parents=True,exist_ok=True)
        failure={'unresolved':unresolved,'crossing':crossing,'scope_violations':scope_violations,'groups':audit}
        args.audit.write_text(json.dumps(failure,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
        bad=[]
        for x in audit:
            m=x['scope_meta']
            if m.get('unresolved') or m.get('crossing'):
                bad.append({
                  'first_anchor':x['first_anchor'],'steps':x['steps'],
                  'unresolved':m.get('unresolved',[]),'crossing':m.get('crossing',[]),
                  'temporary':m.get('temporary',[]),'roots':m.get('roots',[]),
                  'intervals':x.get('intervals',[]),
                  'lines':x.get('diagnostic_lines',[])
                })
        print('INLINE_FITCH_SCOPE_DIAGNOSTIC '+json.dumps(bad,ensure_ascii=False,separators=(',',':')))
        raise ValueError(f'inline Fitch scope failure unresolved={unresolved} crossing={crossing} continuity={scope_violations}')
    # Reject every remaining Fitch table whose source paragraph lies in the
    # protected chapter range.  This is an internal invariant, independent of
    # the workflow-level DOCX gate.
    allids=[pid(p) for p in root.iter(qw('p')) if pid(p)]
    sp=allids.index(START_PID);ep=allids.index(END_PID)
    remaining=[]
    for tbl in root.iter(qw('tbl')):
        if not is_fitch(tbl): continue
        positions=[allids.index(pid(p)) for p in tbl.iter(qw('p')) if pid(p) in allids]
        if any(sp<=z<ep for z in positions):
            remaining.append(caption(tbl))
    if remaining:
        raise ValueError(f'Fitch tables remain in protected chapter range: {remaining}')
    xml=ET.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
    args.output.parent.mkdir(parents=True,exist_ok=True)
    with ZipFile(args.input) as zin,ZipFile(args.output,'w',ZIP_DEFLATED) as zout:
        for info in zin.infolist():zout.writestr(copy(info),xml if info.filename=='word/document.xml' else zin.read(info.filename))
    report={'range':'chapter-one-start-through-q24','unwrapped_fitch_tables':removed,'definition_proofs_formatted':definition_proofs,'canonical_numbered_paragraphs':canonical_numbered,'proof_groups':len(audit),'formatted_steps':sum(x['steps'] for x in audit),'unresolved':0,'crossing':0,'scope_continuity_violations':0,'scope_map_verified':True,'nesting_repairs':nesting_repairs,'inline_scopes_suppressed':inline_scopes_suppressed,'tables_created':0,'remaining_fitch_tables_in_range':0,'bold_removed_from_proof_body':True,'paragraph_alignment':'right RTL','scope_visual':'traditional Fitch paragraph rails: vertical right rail plus one bottom rule on opening assumptions only; no boxes','scope_start_pids':scope_start_pids,'scope_member_pids':scope_member_pids,'traditional_assumption_rule_verified':True,'visible_text_preserved':True,'output_sha256':hashlib.sha256(args.output.read_bytes()).hexdigest()}
    args.audit.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(json.dumps(report,ensure_ascii=False))
if __name__=='__main__':main()
