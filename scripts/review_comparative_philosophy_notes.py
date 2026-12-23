"""Native, reversible philosophical comparisons and source footnotes.

The author's comparative apparatus is appended only to reviewed explanatory
paragraphs, never made a premise of a proof. Precise source passages and
book locators are kept in the manifest. Existing Word runs and footnotes are
kept in place, with independently allocated reference ids.
"""
from pathlib import Path
from zipfile import ZipFile
from io import BytesIO
from copy import copy,deepcopy
from lxml import etree as E
from collections import Counter
from xml.etree import ElementTree as ET
import json
from apply_additional_footnotes import make_note
from apply_arabic_layout import ref

ROOT=Path(__file__).resolve().parents[1]
SOURCE=ROOT/'review/comparative-philosophy-notes.json'
DOC='word/document.xml'; FN='word/footnotes.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
SPACE='{http://www.w3.org/XML/1998/namespace}space'
NS='xmlns:w="http://schemas.openxmlformats.org/wordprocessingml/2006/main"'

def manifest():
    d=json.loads(SOURCE.read_text(encoding='utf-8'));rows=d['rows']
    assert len(rows)==len({x['para_id'] for x in rows})
    assert len(rows)==len({x['note_id'] for x in rows})==len({x['note_para_id'] for x in rows})
    for row in rows:
        assert row['comparison'].startswith('(') and row['comparison'].endswith(')')
        assert not ('؟' in row['comparison'] or '?' in row['comparison'])
        assert not ('http' in row['comparison'] or 'http' in row['footnote'])
        assert row['footnote'] and row['sources']
    return rows

def c14n(p):return E.tostring(p,method='c14n',exclusive=True)
def text_slots(p):return [x.text or '' for x in p.iter(W+'t')]
def note_elem(row):
    note=make_note(row['note_id'],row['note_para_id'],row['footnote'])
    return E.fromstring(ET.tostring(note,encoding='utf-8'))
def ref_elem(row):
    return E.fromstring(('<x '+NS+'>').encode()+ref(row['note_id'])+b'</x>')[0]
def comparison_run(p,row):
    original=[t for t in p.iter(W+'t') if t.text]
    assert original
    parent=original[-1].getparent()
    assert parent.tag==W+'r' and parent.getparent() is p
    run=E.Element(W+'r')
    pr=parent.find(W+'rPr')
    if pr is not None:run.append(deepcopy(pr))
    t=E.SubElement(run,W+'t',{SPACE:'preserve'});t.text=' '+row['comparison']
    return run

def apply(root,notes,*,reverse=False):
    rows=manifest();pids={x['para_id'] for x in rows}
    # On disk all references and records use the sequential occurrence id.
    # Restore the exact original logical ids before verification/reversal.
    added_by_para={r['note_para_id']:str(r['note_id']) for r in rows}
    positive=[n for n in notes.findall(W+'footnote') if int(n.get(W+'id'))>0]
    def new_id(n):
        p=n.find(W+'p')
        return added_by_para.get(p.get(A)) if p is not None else None
    if any(new_id(n) for n in positive):
        assert len(positive)==71+len(rows)
        assert [n.get(W+'id') for n in positive]==[str(x) for x in range(1,len(positive)+1)]
        refs=list(root.iter(W+'footnoteReference'))
        assert [n.get(W+'id') for n in refs]==[str(x) for x in range(1,len(positive)+1)]
        old_count=0;lookup={}
        for n in positive:
            nid=new_id(n)
            if nid is None:old_count+=1;nid=str(old_count)
            lookup[n.get(W+'id')]=nid
            n.set(W+'id',nid)
        assert old_count==71
        for r in refs:r.set(W+'id',lookup[r.get(W+'id')])
    by={}
    for p in root.iter(W+'p'):
        k=p.get(A)
        if k in pids:assert k not in by;by[k]=p
    note_ids={str(row['note_id']) for row in rows}
    defs={n.get(W+'id'):n for n in notes.findall(W+'footnote') if n.get(W+'id') in note_ids}
    assert len(defs)==sum(n.get(W+'id') in note_ids for n in notes.findall(W+'footnote'))
    existing_refs=[n.get(W+'id') for n in root.iter(W+'footnoteReference') if n.get(W+'id') in note_ids]
    assert (not defs and not existing_refs) or (set(defs)==note_ids and Counter(existing_refs)==Counter(note_ids)), 'partial comparative apparatus'
    already=bool(defs)
    if reverse and not already:
        # The early publisher replay precedes reconstruction of some native
        # explanation anchors. No apparatus exists to reverse at this stage.
        # Prove absence of every added note and ref and preserve the initial
        # original notes exactly; forward installation and deployed reversal
        # still require every registered paragraph and exact slots.
        assert not any(new_id(n) for n in positive)
        ids=[n.get(W+'id') for n in positive]
        refs=[n.get(W+'id') for n in root.iter(W+'footnoteReference')]
        assert len(ids)==71 and Counter(ids)==Counter(refs) and len(set(ids))==71
        return 0
    assert set(by)==pids,('comparative anchors missing',sorted(pids-set(by)))
    # Four author-requested lexical changes in the original notes, reversible
    # along with the comparative apparatus. No citation or marker is moved.
    original_terms=json.loads(SOURCE.read_text(encoding='utf-8'))['existing_footnote_terminology']
    assert len(original_terms)==4
    for term in original_terms:
        hits=[n for n in notes.findall(W+'footnote') if n.get(W+'id')==term['note_id']]
        assert len(hits)==1
        ts=list(hits[0].iter(W+'t'));actual=[t.text or '' for t in ts]
        old,new=(term['new_slots'],term['old_slots']) if reverse else (term['old_slots'],term['new_slots'])
        if already and not reverse:assert actual==new
        else:
            assert actual==old and len(old)==len(new)
            for t,v in zip(ts,new,strict=True):
                if t.text:t.text=v
    for row in rows:
        p=by[row['para_id']];expected=row['old_slots'];nid=str(row['note_id'])
        if already:
            assert text_slots(p)==expected+[' '+row['comparison']],(row['para_id'],'comparison text drift')
            assert len(p)>=3 and p[-2].tag==W+'r' and p[-1].tag==W+'r'
            assert c14n(p[-1])==c14n(ref_elem(row)),('reference drift',nid)
            assert [t.text for t in p[-2].iter(W+'t')]==[' '+row['comparison']]
            assert c14n(defs[nid])==c14n(note_elem(row)),('source note drift',nid)
            if reverse:
                p.remove(p[-1]);p.remove(p[-1]);notes.remove(defs[nid])
        else:
            assert text_slots(p)==expected,(row['para_id'],'unapproved comparison anchor')
            assert [n.get(W+'id') for n in p.iter(W+'footnoteReference')]==row.get('existing_footnote_ids',[])
            p.append(comparison_run(p,row));p.append(ref_elem(row));notes.append(note_elem(row))
    refs=[n.get(W+'id') for n in root.iter(W+'footnoteReference')]
    unique=[n.get(W+'id') for n in notes.findall(W+'footnote') if int(n.get(W+'id'))>0]
    assert Counter(refs)==Counter(unique) and len(refs)==len(set(refs)), 'invalid Word footnote bindings'
    # Keep actual footnote records in document occurrence order. Word binds by
    # w:id; this also avoids positional importer mismatches in other readers.
    if not already:
        by_id={n.get(W+'id'):n for n in notes.findall(W+'footnote') if int(n.get(W+'id'))>0}
        assert [v for v in refs if v not in note_ids]==[v for v in unique if v not in note_ids]
        for nid in note_ids:notes.remove(by_id[nid])
        for pos,nid in enumerate(refs):
            if nid in note_ids:
                if pos==0:
                    first=next((n for n in notes if n.tag==W+'footnote' and int(n.get(W+'id'))>0),None)
                    notes.insert(notes.index(first) if first is not None else len(notes),by_id[nid])
                else:
                    notes.insert(notes.index(by_id[refs[pos-1]])+1,by_id[nid])
        unique=[n.get(W+'id') for n in notes.findall(W+'footnote') if int(n.get(W+'id'))>0]
    assert refs==unique, 'footnote records must follow reference occurrence order'
    if not reverse:
        # Positional importers also sort numeric ids; consecutive ids guarantee
        # the same binding in Word and those readers.
        ordered=[n for n in notes.findall(W+'footnote') if int(n.get(W+'id'))>0]
        mapping={nid:str(i) for i,nid in enumerate(refs,1)}
        for n in ordered:n.set(W+'id',mapping[n.get(W+'id')])
        for n in root.iter(W+'footnoteReference'):n.set(W+'id',mapping[n.get(W+'id')])
    return len(rows) if (not already or reverse) else 0

def convert(src,*,reverse=False):
    with ZipFile(src) as z:
        doc=E.fromstring(z.read(DOC));notes=E.fromstring(z.read(FN))
        before=[E.tostring(x,method='c14n') for x in (doc,notes)]
        count=apply(doc,notes,reverse=reverse)
        if not count:return None
        mods={DOC:E.tostring(doc,encoding='UTF-8',xml_declaration=True,standalone=True),FN:E.tostring(notes,encoding='UTF-8',xml_declaration=True,standalone=True)}
        assert apply(doc,notes,reverse=not reverse)==count
        assert [E.tostring(x,method='c14n') for x in (doc,notes)]==before
        result=BytesIO()
        with ZipFile(result,'w') as out:
            out.comment=z.comment
            for it in z.infolist():out.writestr(copy(it),mods.get(it.filename,z.read(it.filename)))
        result.seek(0)
        return result
