#!/usr/bin/env python3
from __future__ import annotations
from copy import copy
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as ET
import argparse, hashlib, importlib.util, json, re

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("qf",HERE/"apply_qabli_fitch_format.py")
qf=importlib.util.module_from_spec(spec);spec.loader.exec_module(qf)
W=qf.W;W14=qf.W14;M=qf.M;NS=qf.NS
q=qf.q;qw=qf.qw

START_PID="6A83B5B5"  # القضية 2
END_PID="69BD7EF4"    # القضية 13 exclusive
CAPTION="ChapterQ2Q12Fitch"
DEF_CAPTION="ChapterQ2Q12DefinitionFitch"
SECTIONS=[
 ("القضية 2","6A83B5B5"),("القضية 2.5","664C52E6"),("القضية 3","40916570"),
 ("القضية 4","51048D67"),("القضية 5","3F887828"),("القضية 6","1F9F01CE"),
 ("القضية 7","5CAADBD4"),("القضية 7.4","55C030DE"),("القضية 7.5","4AAB3B36"),
 ("القضية 7.6","61B2F3A5"),("القضية 8","0582B9DE"),("القضية 8.5","4313AB85"),
 ("القضية 8.7","71CE1829"),("القضية 8.8","57770FF0"),("القضية 9","3235543E"),
 ("القضية 10","2CF5F24B"),("القضية 11","322C0953"),("القضية 12","6912DBC3"),
]

# Hand-read scope map for the proposition groups that the generic detector
# cannot close without crossing scopes.  Intervals are half-open [start,end):
# the result that discharges an assumption is outside that assumption.
LOCAL_MANUAL={
 "29369F20":[],
 "1836405E":[
   (1,14),(6,7),(7,8),(8,9),
   (15,22),(17,18),(18,22),(20,21),(21,22),
   (23,27),(25,26),(26,27),
   (28,32),(30,31),(31,32),
   (33,39),(35,36),(37,38),(38,39),
   (41,42),
   (44,48),(46,47),(47,48),
   (49,53),(51,52),(52,53),
 ],
 "273D7F5B":[
   (5,6),(6,7),(11,12),
   (21,25),(23,24),(24,25),
   (26,30),(28,29),(29,30),
   (31,34),(32,33),(33,34),
   (37,38),(38,39),
 ],
 "0F3025AA":[
   (6,7),
   (8,12),(10,11),(11,12),
   (13,18),(15,16),(16,18),
   (23,24),(24,32),(27,29),(29,32),
   (36,39),(37,38),
 ],
 "4B557B64":[
   (3,8),(9,13),(15,20),(21,26),(27,31),(32,36),(35,36),
   (37,42),
   (43,49),(45,48),(46,47),(47,48),
   (50,56),(55,56),
   (57,62),(60,62),
   (63,68),(66,68),
 ],
 "5F5EC324":[
   (5,6),(6,13),(7,10),(10,13),
   (14,20),(16,17),(17,20),(18,19),(19,20),
   (21,25),(26,30),(31,35),(36,39),
 ],
 "64A4D37E":[(4,8),(9,16),(22,25)],
}
LOCAL_ROOT_OVERRIDES={
 "29369F20":{1,2,3},
 "273D7F5B":{8,35},
 "0F3025AA":{28,33},
 "64A4D37E":{3},
}
# The printed text of q9 contains two consecutive lines numbered 33.
# The later citations and logical sequence treat the second as step 34.
# This override changes analysis numbering only; the displayed source prefix
# is preserved verbatim.
ANALYSIS_NUMBER_OVERRIDE={"6F41AD3D":34}

for _gp,_intervals in LOCAL_MANUAL.items():
    qf.MANUAL[_gp]=list(_intervals)
    qf.MANUAL_AUTHORITATIVE.add(_gp)
for _gp,_roots in LOCAL_ROOT_OVERRIDES.items():
    qf.ROOT_OVERRIDES.setdefault(_gp,set()).update(_roots)

def text_of(x):
    return ''.join((e.text or '') for e in x.iter() if e.tag in (qw('t'),q(M,'t')))
def pid(p): return p.get(q(W14,'paraId'))
def has_pid(x,wanted): return any(pid(p)==wanted for p in x.iter(qw('p')))
def top_index(body,anchor):
    for i,x in enumerate(body):
        if has_pid(x,anchor):return i
    raise ValueError(f"anchor not found {anchor}")
def section_for_index(i,bounds):
    label="باب القضايا"
    for j,(name,start) in enumerate(bounds):
        stop=bounds[j+1][1] if j+1<len(bounds) else 10**9
        if start<=i<stop:return name
    return label

def table_caption(tbl):
    cap=tbl.find('./w:tblPr/w:tblCaption',NS)
    return cap.get(qw('val')) if cap is not None else ''
def set_caption(tbl,val,descr=None):
    pr=tbl.find(qw('tblPr'))
    if pr is None:pr=ET.Element(qw('tblPr'));tbl.insert(0,pr)
    cap=pr.find(qw('tblCaption'))
    if cap is None:cap=ET.SubElement(pr,qw('tblCaption'))
    cap.set(qw('val'),val)
    if descr is not None:cap.set(qw('descr'),descr)

def unwrap_target_tables(root):
    restored=0;tables=0
    for tbl in list(root.xpath(
        f'//w:tbl[w:tblPr/w:tblCaption[@w:val="{CAPTION}"] or w:tblPr/w:tblCaption[@w:val="{DEF_CAPTION}"]]',
        namespaces=NS)):
        parent=tbl.getparent();at=parent.index(tbl);out=[]
        cap=table_caption(tbl)
        if cap==DEF_CAPTION:
            ps=[p for p in tbl.iter(qw('p')) if pid(p)]
            if len(ps)!=1:raise ValueError('cannot unwrap definition Fitch uniquely')
            p=ps[0];p.getparent().remove(p);out=[p];restored+=1
        else:
            for tr in tbl.findall(qw('tr')):
                cells=tr.findall(qw('tc'))
                if not cells:continue
                prefix=''.join(text_of(p) for p in cells[0].iter(qw('p')))
                src=[p for tc in cells[1:] for p in tc.iter(qw('p')) if pid(p)]
                if len(src)!=1:raise ValueError('cannot unwrap chapter Fitch row uniquely')
                p=src[0];p.getparent().remove(p)
                if prefix and not text_of(p).startswith(prefix):qf.prepend_prefix(p,prefix)
                out.append(p);restored+=1
        parent.remove(tbl)
        for p in out:parent.insert(at,p);at+=1
        tables+=1
    return tables,restored

def is_numbered_paragraph(x):
    return x.tag==qw('p') and qf.step_num(text_of(x)) is not None
def collect_groups(body,start,end):
    groups=[];g=[]
    for x in list(body)[start:end]:
        if is_numbered_paragraph(x):
            n=qf.step_num(text_of(x))
            if g and n!=qf.step_num(text_of(g[-1]))+1:
                groups.append(g);g=[]
            g.append(x)
        else:
            if g:groups.append(g);g=[]
    if g:groups.append(g)
    return groups

def set_cell_width(tc,w):
    pr=tc.find(qw('tcPr'))
    if pr is None:pr=ET.SubElement(tc,qw('tcPr'))
    e=pr.find(qw('tcW'))
    if e is None:e=ET.SubElement(pr,qw('tcW'))
    e.set(qw('w'),str(w));e.set(qw('type'),'dxa')

def wrap_single_paragraph(body,p,width,label):
    original=text_of(p);at=body.index(p);body.remove(p)
    tbl=ET.Element(qw('tbl'));pr=ET.SubElement(tbl,qw('tblPr'))
    cap=ET.SubElement(pr,qw('tblCaption'));cap.set(qw('val'),DEF_CAPTION);cap.set(qw('descr'),label)
    ET.SubElement(pr,qw('bidiVisual'))
    tw=ET.SubElement(pr,qw('tblW'));tw.set(qw('w'),str(width));tw.set(qw('type'),'dxa')
    jc=ET.SubElement(pr,qw('jc'));jc.set(qw('val'),'center')
    lay=ET.SubElement(pr,qw('tblLayout'));lay.set(qw('type'),'fixed')
    bs=ET.SubElement(pr,qw('tblBorders'))
    for side in ('top','left','bottom','right','insideH','insideV'):
        e=ET.SubElement(bs,qw(side));e.set(qw('val'),'nil')
    grid=ET.SubElement(tbl,qw('tblGrid'))
    for w in (650,max(4000,width-650)):
        e=ET.SubElement(grid,qw('gridCol'));e.set(qw('w'),str(w))
    tr=ET.SubElement(tbl,qw('tr'));trpr=ET.SubElement(tr,qw('trPr'));ET.SubElement(trpr,qw('cantSplit'))
    num=ET.SubElement(tr,qw('tc'));set_cell_width(num,650);num.append(qf.empty_p())
    stmt=ET.SubElement(tr,qw('tc'));set_cell_width(stmt,max(4000,width-650))
    qf.ensure_p_format(p,'center');qf.apply_font(p);stmt.append(p)
    body.insert(at,tbl)
    if text_of(tbl)!=original:raise ValueError(f'text changed in single-row proof {label}')
    return tbl

def is_embedded_proof(t):
    s=qf.norm(t).strip()
    label=bool(re.match(r'^(?:ت[0-9٠-٩*]+|تعريف\s|التعريف\s)',s))
    proof=('اثباته' in s or 'وبرهانه' in s or 'لنفرض' in s or 'لنفترض' in s)
    return label and proof

def normalize_generated_caption(tbl,label):
    set_caption(tbl,CAPTION,f'Fitch proof; {label}')

def validate_scope_report(audit):
    unresolved=sum(len(x.get('scope_meta',{}).get('unresolved',[])) for x in audit)
    crossing=sum(len(x.get('scope_meta',{}).get('crossing',[])) for x in audit)
    suspicious=[]
    for x in audit:
        meta=x.get('scope_meta',{})
        if not x.get('intervals') and (
            meta.get('temporary') or
            any((c.get('implicit_branch') or c.get('embedded_open')) and c.get('kind')!='root'
                for c in meta.get('candidates',[]))
        ):
            suspicious.append(x['first_anchor'])
    if unresolved or crossing or suspicious:
        raise ValueError(f'Fitch completeness failure unresolved={unresolved} crossing={crossing} suspicious_zero={suspicious}')
    return unresolved,crossing,suspicious

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('input',type=Path);ap.add_argument('output',type=Path)
    ap.add_argument('--audit',type=Path,required=True)
    args=ap.parse_args()
    if args.input.resolve()==args.output.resolve():raise SystemExit('input and output must differ')
    with ZipFile(args.input) as z:raw=z.read('word/document.xml')
    root=ET.fromstring(raw)
    # Install the q9 analysis-only numbering correction before group detection
    # and before qf.make_table calls infer_scopes.
    _original_step_num=qf.step_num
    _override_text={}
    for _p in root.iter(qw('p')):
        _k=pid(_p)
        if _k in ANALYSIS_NUMBER_OVERRIDE:
            _override_text[text_of(_p)]=ANALYSIS_NUMBER_OVERRIDE[_k]
    qf.step_num=lambda s:_override_text.get(s,_original_step_num(s))
    old_tables,restored=unwrap_target_tables(root)
    body=root.find(qw('body'));width=qf.page_width(root)
    children=list(body)
    start=next(i for i,x in enumerate(children) if has_pid(x,START_PID))
    end=next(i for i,x in enumerate(children) if has_pid(x,END_PID))
    bounds=[(name,top_index(body,a)) for name,a in SECTIONS]
    original_range=[(pid(p),text_of(p)) for x in list(body)[start:end] for p in x.iter(qw('p')) if pid(p)]

    # One-row visible Fitch treatment for definition paragraphs containing an internal proof.
    wrapped=[]
    for x in list(body)[start:end]:
        if x.tag!=qw('p'):continue
        t=text_of(x)
        if is_embedded_proof(t):
            k=pid(x);label=next((n for n,a in reversed(SECTIONS) if top_index(body,a)<=body.index(x)), 'باب القضايا')
            wrap_single_paragraph(body,x,width,f'{label} definition proof {k}')
            wrapped.append({'anchor':k,'section':label,'text_sha256':hashlib.sha256(t.encode()).hexdigest()})

    # Recompute indexes after wrapping.
    children=list(body);start=next(i for i,x in enumerate(children) if has_pid(x,START_PID));end=next(i for i,x in enumerate(children) if has_pid(x,END_PID))
    bounds=[(name,top_index(body,a)) for name,a in SECTIONS]
    groups=collect_groups(body,start,end)
    audit=[];converted=[]
    for group in reversed(groups):
        parent=group[0].getparent()
        if parent is not body:continue
        indices=[parent.index(p) for p in group]
        if indices!=list(range(indices[0],indices[0]+len(group))):raise ValueError('noncontiguous proof group')
        label=section_for_index(indices[0],bounds);before=[text_of(p) for p in group];at=indices[0]
        for p in group:parent.remove(p)
        local=[];tbl=qf.make_table(group,width,local);normalize_generated_caption(tbl,label);parent.insert(at,tbl)
        if len(local)!=1:raise ValueError('unexpected audit group count')
        after=[]
        for tr in tbl.findall(qw('tr')):
            cells=tr.findall(qw('tc'))
            if cells:after.append(''.join(text_of(tc) for tc in cells))
        if after!=before:raise ValueError(f'literal text changed in {label} {pid(group[0])}')
        rec=local[0];rec['chapter_section']=label;audit.append(rec)
        converted.append({'section':label,'first_anchor':pid(group[0]),'steps':len(group)})
    audit.reverse();converted.reverse()

    # Every original target-range paragraph survives exactly once with identical visible text.
    source_ids={a for a,_ in original_range}
    after_map={}
    for x in body:
        for p in x.iter(qw('p')):
            k=pid(p)
            if not k or k not in source_ids:continue
            if k in after_map:raise ValueError(f'duplicate source paragraph {k}')
            visible=text_of(p)
            tr=p.getparent()
            while tr is not None and tr.tag!=qw('tr') and tr is not body:
                tr=tr.getparent()
            if tr is not None and tr.tag==qw('tr'):
                tbl=tr.getparent()
                while tbl is not None and tbl.tag!=qw('tbl') and tbl is not body:
                    tbl=tbl.getparent()
                if tbl is not None and tbl.tag==qw('tbl') and table_caption(tbl)==CAPTION:
                    cells=tr.findall(qw('tc'))
                    if cells:
                        prefix=''.join(text_of(z) for z in cells[0].iter(qw('p')))
                        if prefix and not visible.startswith(prefix):
                            visible=prefix+visible
            after_map[k]=visible
    for k,t in original_range:
        if k not in after_map or after_map[k]!=t:
            raise ValueError(f'source text changed or lost {k}: {after_map.get(k)!r} != {t!r}')

    by_section={}
    for name,_ in SECTIONS:
        recs=[x for x in audit if x['chapter_section']==name]
        by_section[name]={
          'proof_groups':len(recs),
          'formatted_steps':sum(x['steps'] for x in recs),
          'groups_with_scopes':sum(bool(x['intervals']) for x in recs),
          'temporary_assumptions':sum(len(x['scope_meta']['temporary']) for x in recs),
          'scope_intervals':sum(len(x['intervals']) for x in recs),
          'lines_inside_scopes':sum(sum(bool(r['active']) for r in x['active_scopes_by_line']) for x in recs),
          'unresolved':sum(len(x['scope_meta']['unresolved']) for x in recs),
          'crossing':sum(len(x['scope_meta']['crossing']) for x in recs),
        }
    unresolved=sum(len(x.get('scope_meta',{}).get('unresolved',[])) for x in audit)
    crossing=sum(len(x.get('scope_meta',{}).get('crossing',[])) for x in audit)
    suspicious=[
      x['first_anchor'] for x in audit
      if not x.get('intervals') and (
        x.get('scope_meta',{}).get('temporary')
        or any((z.get('implicit_branch') or z.get('embedded_open')) and z.get('kind')!='root'
               for z in x.get('scope_meta',{}).get('candidates',[]))
      )
    ]
    report={
      'input_sha256':hashlib.sha256(args.input.read_bytes()).hexdigest(),
      'range':{'start_para_id':START_PID,'end_para_id_exclusive':END_PID},
      'sections':[x[0] for x in SECTIONS],
      'analysis_only_number_overrides':ANALYSIS_NUMBER_OVERRIDE,
      'manual_scope_groups':sorted(LOCAL_MANUAL),
      'root_scope_overrides':{k:sorted(v) for k,v in LOCAL_ROOT_OVERRIDES.items()},
      'unwrapped_previous_target_tables':old_tables,'restored_previous_steps':restored,
      'converted_step_groups':converted,
      'definition_proofs_wrapped':wrapped,
      'proof_groups':len(audit),'formatted_steps':sum(x['steps'] for x in audit),
      'temporary_assumptions':sum(len(x['scope_meta']['temporary']) for x in audit),
      'scope_intervals':sum(len(x['intervals']) for x in audit),
      'max_depth':max([x['max_depth'] for x in audit] or [0]),
      'unresolved_temporary_assumptions':unresolved,'crossing_scope_pairs':crossing,
      'suspicious_zero_scope_groups':suspicious,
      'literal_source_paragraph_text_preserved':True,
      'section_stats':by_section,'groups':audit
    }
    args.audit.parent.mkdir(parents=True,exist_ok=True)
    args.audit.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\\n',encoding='utf-8')
    if unresolved or crossing or suspicious:
        print(json.dumps({'completeness_failure':{
          'unresolved':unresolved,'crossing':crossing,'suspicious_zero':suspicious}},ensure_ascii=False))
        raise ValueError(f'Fitch completeness failure unresolved={unresolved} crossing={crossing} suspicious_zero={suspicious}')
    outxml=ET.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
    args.output.parent.mkdir(parents=True,exist_ok=True)
    with ZipFile(args.input) as zin,ZipFile(args.output,'w') as zout:
        zout.comment=zin.comment
        for info in zin.infolist():zout.writestr(copy(info),outxml if info.filename=='word/document.xml' else zin.read(info.filename))
    with ZipFile(args.input) as a,ZipFile(args.output) as b:
        if b.testzip() is not None or a.namelist()!=b.namelist():raise ValueError('DOCX package damaged')
        for n in a.namelist():
            if n!='word/document.xml' and a.read(n)!=b.read(n):raise ValueError(f'unexpected package change {n}')
    report['output_sha256']=hashlib.sha256(args.output.read_bytes()).hexdigest()
    args.audit.parent.mkdir(parents=True,exist_ok=True)
    args.audit.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:v for k,v in report.items() if k!='groups'},ensure_ascii=False))

if __name__=='__main__':main()
