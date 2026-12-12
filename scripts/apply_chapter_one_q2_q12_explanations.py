#!/usr/bin/env python3
from pathlib import Path
from zipfile import ZipFile
from copy import copy
from lxml import etree as ET
import hashlib, json, sys

ROOT=Path(__file__).resolve().parents[1]
MANIFEST=ROOT/'review/chapter-one-q2-q12-explanations.json'
DOC='word/document.xml'
FN='word/footnotes.xml'
W='http://schemas.openxmlformats.org/wordprocessingml/2006/main'
W14='http://schemas.microsoft.com/office/word/2010/wordml'
M='http://schemas.openxmlformats.org/officeDocument/2006/math'
XML='http://www.w3.org/XML/1998/namespace'
NS={'w':W,'w14':W14,'m':M}
q=lambda ns,t:f'{{{ns}}}{t}'
qw=lambda t:q(W,t)

def pid(p): return p.get(q(W14,'paraId'))
def txt(x): return ''.join((t.text or '') for t in x.iter(qw('t')))
def parse(raw): return ET.fromstring(raw)
def by_pid(root):
    out={}
    for p in root.iter(qw('p')):
        k=pid(p)
        if k:
            if k in out: raise ValueError(f'duplicate paraId {k}')
            out[k]=p
    return out

def set_prop(parent,tag,**attrs):
    e=parent.find(qw(tag))
    if e is None: e=ET.SubElement(parent,qw(tag))
    for k,v in attrs.items():e.set(qw(k),str(v))
    return e

def new_run(text,size=32,bold=False,force_normal=False):
    r=ET.Element(qw('r'));rp=ET.SubElement(r,qw('rPr'))
    fonts=ET.SubElement(rp,qw('rFonts'))
    for k in ('ascii','hAnsi','eastAsia','cs'):fonts.set(qw(k),'Traditional Arabic')
    ET.SubElement(rp,qw('rtl'))
    for tag in ('sz','szCs'):
        e=ET.SubElement(rp,qw(tag));e.set(qw('val'),str(size))
    if bold or force_normal:
        for tag in ('b','bCs'):
            e=ET.SubElement(rp,qw(tag));e.set(qw('val'),'1' if bold else '0')
    t=ET.SubElement(r,qw('t'));t.text=text
    if text[:1].isspace() or text[-1:].isspace():t.set(q(XML,'space'),'preserve')
    return r

def normalize_explanatory_heading(p):
    pr=p.find(qw('pPr'))
    if pr is None:pr=ET.Element(qw('pPr'));p.insert(0,pr)
    st=pr.find(qw('pStyle'))
    if st is None:st=ET.SubElement(pr,qw('pStyle'))
    st.set(qw('val'),'Heading3')
    if pr.find(qw('bidi')) is None:ET.SubElement(pr,qw('bidi'))
    jc=pr.find(qw('jc'))
    if jc is None:jc=ET.SubElement(pr,qw('jc'))
    jc.set(qw('val'),'center')
    for r in p.iter(qw('r')):
        rp=r.find(qw('rPr'))
        if rp is None:rp=ET.Element(qw('rPr'));r.insert(0,rp)
        for tag in ('b','bCs'):
            e=rp.find(qw(tag))
            if e is None:e=ET.SubElement(rp,qw(tag))
            e.set(qw('val'),'1')

def normalize_explanatory_body(p):
    pr=p.find(qw('pPr'))
    if pr is None:pr=ET.Element(qw('pPr'));p.insert(0,pr)
    st=pr.find(qw('pStyle'))
    if st is None:st=ET.SubElement(pr,qw('pStyle'))
    st.set(qw('val'),'Normal')
    if pr.find(qw('bidi')) is None:ET.SubElement(pr,qw('bidi'))
    jc=pr.find(qw('jc'))
    if jc is None:jc=ET.SubElement(pr,qw('jc'))
    jc.set(qw('val'),'both')
    ol=pr.find(qw('outlineLvl'))
    if ol is None:ol=ET.SubElement(pr,qw('outlineLvl'))
    ol.set(qw('val'),'9')
    for r in p.iter(qw('r')):
        rp=r.find(qw('rPr'))
        if rp is None:rp=ET.Element(qw('rPr'));r.insert(0,rp)
        for tag in ('b','bCs'):
            e=rp.find(qw(tag))
            if e is None:e=ET.SubElement(rp,qw(tag))
            e.set(qw('val'),'0')

def paragraph(para_id,text,heading=False):
    p=ET.Element(qw('p'),{q(W14,'paraId'):para_id,q(W14,'textId'):'77777777'})
    pr=ET.SubElement(p,qw('pPr'))
    st=ET.SubElement(pr,qw('pStyle'));st.set(qw('val'),'Heading3' if heading else 'Normal')
    if heading:
        ET.SubElement(pr,qw('keepNext'));ET.SubElement(pr,qw('keepLines'))
    ET.SubElement(pr,qw('bidi'))
    snap=ET.SubElement(pr,qw('snapToGrid'));snap.set(qw('val'),'0')
    sp=ET.SubElement(pr,qw('spacing'));sp.set(qw('before'),'100' if heading else '0');sp.set(qw('after'),'80');sp.set(qw('line'),'280');sp.set(qw('lineRule'),'auto')
    jc=ET.SubElement(pr,qw('jc'));jc.set(qw('val'),'center' if heading else 'both')
    if not heading:
        ol=ET.SubElement(pr,qw('outlineLvl'));ol.set(qw('val'),'9')
    p.append(new_run(text,36 if heading else 32,bold=heading,force_normal=not heading))
    return p

def note_ref_run(nid):
    r=ET.Element(qw('r'));rp=ET.SubElement(r,qw('rPr'))
    st=ET.SubElement(rp,qw('rStyle'));st.set(qw('val'),'FootnoteReference')
    ET.SubElement(rp,qw('rtl'))
    ref=ET.SubElement(r,qw('footnoteReference'));ref.set(qw('id'),str(nid))
    return r

def note_paragraph(para_id,nid,text):
    p=ET.Element(qw('p'),{q(W14,'paraId'):para_id,q(W14,'textId'):'77777777'})
    pr=ET.SubElement(p,qw('pPr'))
    st=ET.SubElement(pr,qw('pStyle'));st.set(qw('val'),'FootnoteText')
    ET.SubElement(pr,qw('bidi'))
    jc=ET.SubElement(pr,qw('jc'));jc.set(qw('val'),'right')
    r0=ET.SubElement(p,qw('r'));rp0=ET.SubElement(r0,qw('rPr'))
    rs=ET.SubElement(rp0,qw('rStyle'));rs.set(qw('val'),'FootnoteReference')
    ET.SubElement(rp0,qw('rtl'))
    ET.SubElement(r0,qw('footnoteRef'))
    p.append(new_run(' '+text,24))
    return p

def semantic_text_snapshot(root):
    return [(pid(p),txt(p)) for p in root.iter(qw('p')) if pid(p)]

def patch(path:Path,report_path:Path|None=None,preserve_existing_text:bool=False):
    data=json.loads(MANIFEST.read_text(encoding='utf-8'))
    with ZipFile(path) as z:
        docraw=z.read(DOC);fnraw=z.read(FN)
    root=parse(docraw);fnroot=parse(fnraw)
    before=by_pid(root)
    before_ids=list(before)
    before_text={k:txt(v) for k,v in before.items()}
    before_math=[ET.tostring(x) for x in root.iter(q(M,'oMath'))]
    applied_sections=0
    for s in data['sections']:
        sid=s['id']
        if sid in before:
            if not preserve_existing_text and txt(before[sid])!=s['title']:
                raise ValueError(f'existing section mismatch {sid}')
            if preserve_existing_text and not txt(before[sid]).strip():
                raise ValueError(f'empty existing section heading {sid}')
            normalize_explanatory_heading(before[sid])
            for i,t in enumerate(s['paras'],1):
                bid=f'{int(sid,16)+i:08X}'
                bp=before.get(bid)
                if bp is None:
                    raise ValueError(f'missing existing explanatory body {bid}')
                if not preserve_existing_text and txt(bp)!=t:
                    raise ValueError(f'existing explanatory body mismatch {bid}')
                if preserve_existing_text and not txt(bp).strip():
                    raise ValueError(f'empty existing explanatory body {bid}')
                normalize_explanatory_body(bp)
            continue
        anchor=before.get(s['before'])
        if anchor is None:raise ValueError(f'missing section anchor {s["before"]}')
        parent=anchor.getparent();at=parent.index(anchor)
        items=[paragraph(sid,s['title'],True)]
        for i,t in enumerate(s['paras'],1):
            items.append(paragraph(f'{int(sid,16)+i:08X}',t,False))
        for x in items:
            parent.insert(at,x);at+=1
        applied_sections+=1
    # Refresh after paragraph insertion.
    current=by_pid(root)
    note_by_para={pid(p):p for p in fnroot.iter(qw('p')) if pid(p)}
    used={int(x.get(qw('id'))) for x in fnroot.findall(qw('footnote'))}
    next_id=max(used)+1
    applied_notes=0
    for n in data['footnotes']:
        note_pid=n['id']
        if note_pid in note_by_para:
            current_note=txt(note_by_para[note_pid]).strip()
            if not preserve_existing_text and current_note!=n['text']:
                raise ValueError(f'existing footnote mismatch {note_pid}')
            if preserve_existing_text and not current_note:
                raise ValueError(f'empty existing footnote {note_pid}')
            continue
        anchor=current.get(n['anchor'])
        if anchor is None:raise ValueError(f'missing note anchor {n["anchor"]}')
        nid=next_id;next_id+=1
        anchor.append(note_ref_run(nid))
        fn=ET.Element(qw('footnote'));fn.set(qw('id'),str(nid))
        fn.append(note_paragraph(note_pid,nid,n['text']))
        fnroot.append(fn);note_by_para[note_pid]=fn[0]
        applied_notes+=1
    after=by_pid(root)
    # Old paragraph visible text and order are preserved; additions are the only new IDs.
    old_after=[k for k in after if k in before]
    if old_after!=before_ids:raise ValueError('pre-existing paragraph order changed')
    for k,t in before_text.items():
        if txt(after[k])!=t:raise ValueError(f'visible text changed {k}')
    expected_ids=set()
    for s in data['sections']:
        expected_ids.add(s['id'])
        expected_ids.update(f'{int(s["id"],16)+i:08X}' for i in range(1,len(s['paras'])+1))
    missing=expected_ids-set(after)
    if missing:raise ValueError(f'missing added paragraphs {sorted(missing)}')
    for s in data['sections']:
        if not preserve_existing_text and txt(after[s['id']])!=s['title']:
            raise ValueError('section title mismatch')
        if preserve_existing_text and not txt(after[s['id']]).strip():
            raise ValueError('empty section title')
        ppr=after[s['id']].find(qw('pPr'))
        if ppr.find(qw('pStyle')).get(qw('val'))!='Heading3':raise ValueError('section heading style')
        if ppr.find(qw('jc')).get(qw('val'))!='center':raise ValueError('section heading alignment')
        for r in after[s['id']].iter(qw('r')):
            if not txt(r).strip(): continue
            rp=r.find(qw('rPr'))
            if rp is None: raise ValueError('section heading run properties missing')
            for tag in ('b','bCs'):
                b=rp.find(qw(tag))
                if b is None or b.get(qw('val')) not in ('1','true','on'):
                    raise ValueError('section heading must be bold')
        for i,t in enumerate(s['paras'],1):
            bid=f'{int(s["id"],16)+i:08X}'
            bp=after[bid]
            if not preserve_existing_text and txt(bp)!=t:
                raise ValueError(f'explanatory body mismatch {bid}')
            if preserve_existing_text and not txt(bp).strip():
                raise ValueError(f'empty explanatory body {bid}')
            ppr=bp.find(qw('pPr'))
            if ppr.find(qw('pStyle')).get(qw('val'))!='Normal':raise ValueError('explanatory body style')
            for r in bp.iter(qw('r')):
                if not txt(r).strip(): continue
                rp=r.find(qw('rPr'))
                if rp is None:raise ValueError('explanatory body run properties missing')
                for tag in ('b','bCs'):
                    b=rp.find(qw(tag))
                    if b is None or b.get(qw('val')) not in ('0','false','off'):
                        raise ValueError('explanatory body must be regular')
    if [ET.tostring(x) for x in root.iter(q(M,'oMath'))]!=before_math:raise ValueError('math changed')
    # Every positive footnote id in the final package must have exactly one
    # in-document reference. Repair stale orphan notes left by earlier editing
    # passes, but never silently discard one of this manifest's own notes.
    refs=[x.get(qw('id')) for x in root.iter(qw('footnoteReference'))]
    if len(refs)!=len(set(refs)):
        raise ValueError('duplicate footnote reference')
    manifest_note_pids={n['id'] for n in data['footnotes']}
    orphan_footnotes_removed=[]
    for fn in list(fnroot.findall(qw('footnote'))):
        fid=fn.get(qw('id'))
        if int(fid)<=0 or fid in refs:
            continue
        pids={pid(p) for p in fn.iter(qw('p')) if pid(p)}
        if pids & manifest_note_pids:
            raise ValueError(f'manifest footnote lacks reference {fid}')
        fnroot.remove(fn)
        orphan_footnotes_removed.append(fid)
    ids={x.get(qw('id')) for x in fnroot.findall(qw('footnote')) if int(x.get(qw('id')))>0}
    if set(refs)!=ids:
        raise ValueError('footnote/reference mismatch after orphan repair')
    for n in data['footnotes']:
        p=next((p for p in fnroot.iter(qw('p')) if pid(p)==n['id']),None)
        if p is None:
            raise ValueError(f'missing footnote {n["id"]}')
        current_note=txt(p).strip()
        if not preserve_existing_text and current_note!=n['text']:
            raise ValueError(f'footnote text mismatch {n["id"]}')
        if preserve_existing_text and not current_note:
            raise ValueError(f'empty footnote {n["id"]}')
        if p.find('.//'+qw('bidi')) is None:raise ValueError('footnote bidi missing')
    outdoc=ET.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
    outfn=ET.tostring(fnroot,encoding='UTF-8',xml_declaration=True,standalone=True)
    tmp=path.with_suffix('.q2q12-explanations.tmp')
    with ZipFile(path) as zin,ZipFile(tmp,'w') as zout:
        zout.comment=zin.comment
        for info in zin.infolist():
            payload=outdoc if info.filename==DOC else outfn if info.filename==FN else zin.read(info.filename)
            zout.writestr(copy(info),payload)
    with ZipFile(path) as a,ZipFile(tmp) as b:
        if b.testzip() is not None or a.namelist()!=b.namelist():raise ValueError('DOCX package damaged')
        for name in a.namelist():
            if name not in (DOC,FN) and a.read(name)!=b.read(name):raise ValueError(f'unexpected part changed {name}')
    tmp.replace(path)
    report={
      'manifest_sha256':hashlib.sha256(MANIFEST.read_bytes()).hexdigest(),
      'output_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),
      'requested_sections':len(data['sections']),
      'requested_footnotes':len(data['footnotes']),
      'new_sections_this_run':applied_sections,
      'new_footnotes_this_run':applied_notes,
      'all_section_ids_present':True,
      'all_footnotes_present':True,
      'preexisting_visible_text_preserved':True,
      'preexisting_paragraph_order_preserved':True,
      'math_preserved':True,
      'headings':'Heading3 centered RTL explicit bold',
      'explanatory_body':'Normal RTL explicit regular weight',
      'footnotes':'native OOXML RTL',
      'orphan_footnotes_removed':sorted(orphan_footnotes_removed,key=int),
      'text_policy':'preserve_existing_cleaned_text' if preserve_existing_text else 'manifest_exact'
    }
    if report_path:
        report_path.parent.mkdir(parents=True,exist_ok=True)
        report_path.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(report,ensure_ascii=False))
    return report

if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser()
    ap.add_argument('docx',type=Path,nargs='?',default=ROOT/'edits/r2-reviewed.docx')
    ap.add_argument('report',type=Path,nargs='?',default=ROOT/'review/chapter-one-q2-q12-explanations-verification.json')
    ap.add_argument('--preserve-existing-text',action='store_true',
                    help='when generated explanatory IDs already exist keep their current cleaned prose and normalize only structure and typography')
    ns=ap.parse_args()
    patch(ns.docx,ns.report,preserve_existing_text=ns.preserve_existing_text)
