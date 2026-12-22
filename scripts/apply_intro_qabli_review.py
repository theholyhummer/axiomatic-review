"""Apply only the reviewed changes to the final Arabic text, before Word checks."""
import argparse
import json
import re
from copy import copy, deepcopy
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as ET
from reviewed_qabli_fitch import repair_reviewed_qabli_fitch
from apply_qabli_exhaustive_divisions import edges, resize_proof, rows
from reviewed_qabli_m0_layout import repair_m21_carrier
from proof_explanation_appendix import publish as publish_proof_explanations
from review_round1_overlay import apply_round1
from review_round2_overlay import apply_round2
from review_round3_overlay import apply_round3
from review_round4_overlay import apply_round4
from review_round5_overlay import apply_round5
from review_round6_overlay import apply_round6
from review_round7_overlay import apply_round7
from review_round8_overlay import apply_round8, native_pair as round8_native_pair, SOURCE as ROUND8_SOURCE
from review_round9_overlay import apply_round9
from review_round10_overlay import apply_round10
from review_round12_overlay import apply_round12
from review_round11_overlay import apply_round11
from review_intro_drop_cap import apply as apply_intro_drop_cap
from review_ibn_taymiyya_genus_signal import apply_signal as apply_genus_signal
from review_q24_q25_geometry import apply_geometry as apply_q24_q25_geometry
from review_q20_page_flow import apply_q20_page_flow
from review_first_section_prelude import apply_prelude
from review_differentiation_intro import apply_intro as apply_differentiation_intro, apply_reciprocal as apply_differentiation_return
from review_philosopher_differentiation import apply_comparison
from reviewed_qabli6_row12 import apply_geometry as apply_qabli6_row12_geometry, restore_for_replay as restore_qabli6_row12_geometry
from reviewed_qabli6_page_rows import apply_geometry as apply_qabli6_page_geometry, restore_for_replay as restore_qabli6_page_geometry

W = "{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
PID = "{http://schemas.microsoft.com/office/word/2010/wordml}paraId"
DOCUMENT = "word/document.xml"
LEDGER = Path(__file__).resolve().parents[1] / "review/intro-qabli-paragraphs.json"
REVIEWED_TOC_HEADING = "3CDC7503"


def tokens(text):
    return re.findall(r"\d+|[A-Za-z]+|[¬∧∨→⊥∀∃⊢↔*Γφ=≠]|«[^»]+»", text)


def sync_reviewed_toc_caption(root, heading, record):
    """Refresh only the literal caption; the existing PAGEREF owns the page."""
    style = heading.find(W + "pPr/" + W + "pStyle")
    bookmarks = [n for n in heading.findall(W + "bookmarkStart")
                 if (n.get(W + "name") or "").startswith("DToc")]
    if style is None or style.get(W + "val") != "Heading3" or len(bookmarks) != 1:
        raise ValueError(f"Detailed TOC heading layout changed at {REVIEWED_TOC_HEADING}")
    bookmark = bookmarks[0]
    name, bid = bookmark.get(W + "name"), bookmark.get(W + "id")
    starts = [n for n in root.iter(W + "bookmarkStart") if n.get(W + "name") == name]
    ends = [n for n in root.iter(W + "bookmarkEnd") if bid and n.get(W + "id") == bid]
    if len(starts) != 1 or len(ends) != 1 or ends[0].getparent() is not heading:
        raise ValueError(f"Ambiguous or incomplete detailed TOC bookmark {name}")
    links = [n for n in root.iter(W + "hyperlink") if n.get(W + "anchor") == name]
    if len(links) != 1:
        raise ValueError(f"Expected one detailed TOC link to {name}")
    link = links[0]
    row = link.getparent()
    content = row.getparent()
    container = content.getparent()
    marker = container.find(W + "sdtPr/" + W + "tag")
    row_style = row.find(W + "pPr/" + W + "pStyle")
    fields = [(n.text or "").split() for n in row.iter(W + "instrText")]
    nodes = list(link.iter(W + "t"))
    if (row.tag != W + "p" or content.tag != W + "sdtContent" or
            container.tag != W + "sdt" or marker is None or
            marker.get(W + "val") != "ClassicDetailedTOC" or
            row_style is None or row_style.get(W + "val") != "TOC3" or
            fields != [["PAGEREF", name, "\\h"]] or len(nodes) != 1):
        raise ValueError(f"Detailed TOC row layout changed for {name}")

    title = "".join(n.text or "" for n in heading.iter(W + "t"))
    if title != record["after"]:
        raise ValueError(f"Detailed TOC heading not in reviewed state: {name}")
    if nodes[0].text == title:
        return False
    if nodes[0].text != record["before"]:
        raise ValueError(f"Unexpected detailed TOC caption for {name}")
    nodes[0].text = title
    return True


def keep_reviewed_m11_m12_forks(root):
    # Group only these two reviewed branches with their full-width proofs
    # and the following joins. Keep the rails native at the original slots.
    plans={
        '04298997': ('48900C0F','592B7E75','749F2DBC'),
        '79A6CCE6': ('0F0F8586','618223CB'),
    }
    ledger_path=Path(__file__).resolve().parents[1]/'review/qabli-one-ordered-native-review.json'
    ledger=json.loads(ledger_path.read_text(encoding='utf-8'))['paragraphs']
    required=set(plans)|{anchor for group in plans.values() for anchor in group}
    if not required & ledger.keys(): return None
    assert required <= ledger.keys(), 'partial M11/M12 review'
    ps={p.get(PID):p for p in root.iter(W+'p') if p.get(PID) in required}
    assert set(ps)==required
    assert all([n.text or '' for n in ps[k].iter(W+'t')]==ledger[k]['after'] for k in required), 'unreviewed M11/M12 fork'
    changed=0
    def keep_with_next(p):
        nonlocal changed
        pr=p.find(W+'pPr')
        if pr is None:
            pr=ET.Element(W+'pPr')
            p.insert(0,pr)
        keep=pr.find(W+'keepNext')
        if keep is None:
            idx=int(len(pr)>0 and pr[0].tag==W+'pStyle')
            pr.insert(idx,ET.Element(W+'keepNext',{W+'val':'1'}))
            changed+=1
        else:
            assert keep.get(W+'val','1')=='1'
    for opening,branches in plans.items():
        pivot=next(ps[opening].iterancestors(W+'tr'))
        tr=pivot.getnext()
        assert tr is not None and tr.tag==W+'tr'
        assert tuple(p.get(PID) for p in tr.iter(W+'p') if p.get(PID))==branches
        pr=tr.find(W+'trPr')
        if pr is None:
            pr=ET.Element(W+'trPr')
            tr.insert(0,pr)
        if pr.find(W+'cantSplit') is None:
            ET.SubElement(pr,W+'cantSplit')
            changed+=1
        for row in (pivot,tr):
            for p in row.iter(W+'p'):
                keep_with_next(p)
    rubrics={'42D213A9','10490CE5'}
    metadata=[p for p in root.iter(W+'p') if p.get(PID) in rubrics]
    assert {p.get(PID) for p in metadata}==rubrics
    for p in metadata:
        keep_with_next(p)
    return changed

def repair_m14_continuous_scope(root):
    # The fourth step now completes a conditional test inside its prose.
    # Only step one opens a Fitch scope in this proof.
    k='6F6C490E'
    native=Path(__file__).resolve().parents[1]/'review/qabli-one-ordered-native-review.json'
    rec=json.loads(native.read_text(encoding='utf-8'))['paragraphs'].get(k)
    if rec is None:
        return 0
    ps=[p for p in root.iter(W+'p') if p.get(PID)==k]
    assert len(ps)==1 and [n.text or '' for n in ps[0].iter(W+'t')]==rec['after']
    row=next(ps[0].iterancestors(W+'tr'))
    table=row.getparent()
    assert table.find(W+'tblPr/'+W+'tblCaption').get(W+'val')=='QabliFitch'
    assert tuple(p.get(PID) for p in table.iter(W+'p') if p.get(PID))==(
        '148888EF','54F9F823','14B14337','6F6C490E','283B8125','0DD62104','6ABD4F3F')
    cells=row.findall(W+'tc')
    assert len(cells)==3
    borders=lambda cell: cell.find(W+'tcPr/'+W+'tcBorders')
    assert borders(cells[1]).find(W+'right').get(W+'val')=='single'
    changed=0
    for cell in cells[1:]:
        rule=borders(cell).find(W+'bottom')
        assert rule.get(W+'val') in ('single','nil')
        if rule.get(W+'val')=='single':
            rule.attrib.clear()
            rule.set(W+'val','nil')
            changed+=1
    claims=[p for p in root.iter(W+'p') if p.get(PID)=='0E7AB543']
    assert len(claims)==1
    pr=claims[0].find(W+'pPr')
    assert pr is not None
    keep=pr.find(W+'keepNext')
    if keep is None:
        idx=int(len(pr)>0 and pr[0].tag==W+'pStyle')
        pr.insert(idx,ET.Element(W+'keepNext',{W+'val':'1'}))
        changed+=1
    else:
        assert keep.get(W+'val','1')=='1'
    return changed


def repair_m18_continuous_scope(root):
    """Remove just the two unused inner openings after the exact prose overlay."""
    ids=('27C5FC23','71668562','0517E310','006E8401','2ACACDC4','4144A2E8','012A874C')
    native=Path(__file__).resolve().parents[1]/'review/qabli-one-ordered-native-review.json'
    ledger=json.loads(native.read_text(encoding='utf-8'))['paragraphs']
    if not any(key in ledger for key in ids):
        return 0
    hits=[p for p in root.iter(W+'p') if p.get(PID) in ids]
    assert tuple(p.get(PID) for p in hits)==ids
    assert all([n.text or '' for n in p.iter(W+'t')]==ledger[key]['after']
               for p,key in zip(hits,ids,strict=True))
    rr=[next(p.iterancestors(W+'tr')) for p in hits]
    table=rr[0].getparent()
    assert list(table.findall(W+'tr'))==rr
    assert table.find(W+'tblPr/'+W+'tblCaption').get(W+'val')=='QabliFitch'
    assert [n.get(W+'w') for n in table.findall(W+'tblGrid/'+W+'gridCol')]==['760','175','175','9356']
    assert all(row.find(W+'trPr/'+W+'cantSplit') is not None for row in rr)
    changed=0
    width=lambda c: c.find(W+'tcPr/'+W+'tcW').get(W+'w')
    side=lambda c,s: c.find(W+'tcPr/'+W+'tcBorders/'+W+s)
    opening=rr[0].findall(W+'tc')
    assert [width(c) for c in opening]==['760','175','9531']
    assert side(opening[1],'right').get(W+'val')=='single'
    rail_bottom=side(opening[1],'bottom')
    body_bottom=side(opening[2],'bottom')
    assert body_bottom.get(W+'val')=='single'
    if rail_bottom.get(W+'val')=='nil':
        rail_bottom.attrib.clear()
        rail_bottom.attrib.update(body_bottom.attrib)
        changed+=1
    else:
        assert dict(rail_bottom.attrib)==dict(body_bottom.attrib)
    for row in rr[2:4]:
        cells=row.findall(W+'tc')
        body=cells[-1]
        assert side(cells[1],'right').get(W+'val')=='single'
        pr=body.find(W+'tcPr')
        span=pr.find(W+'gridSpan')
        bottom=side(body,'bottom')
        if len(cells)==4:
            assert [width(c) for c in cells]==['760','175','175','9356']
            assert side(cells[2],'right').get(W+'val')=='single'
            assert span is None and bottom.get(W+'val')=='single'
            assert not any(n.text for n in cells[2].iter(W+'t'))
            row.remove(cells[2])
            w=pr.find(W+'tcW')
            w.set(W+'w','9531')
            pr.insert(pr.index(w)+1,ET.Element(W+'gridSpan',{W+'val':'2'}))
            bottom.attrib.clear()
            bottom.set(W+'val','nil')
            changed+=1
        else:
            assert len(cells)==3 and [width(c) for c in cells]==['760','175','9531']
            assert span is not None and span.get(W+'val')=='2' and bottom.get(W+'val')=='nil'
    return changed


def keep_m20_reviewed_fork(root):
    """Keep M20's native fork and join together under its parent opening."""
    plan=('3AC3AA25','7F63155E','1737C5BD','51A9B09C','75E93F6A','1032B12F')
    native=Path(__file__).resolve().parents[1]/'review/qabli-one-ordered-native-review.json'
    ledger=json.loads(native.read_text(encoding='utf-8'))['paragraphs']
    ids=set(plan)
    if not ids & ledger.keys():
        return 0
    assert ids <= ledger.keys()
    ps=[p for p in root.iter(W+'p') if p.get(PID) in ids]
    assert tuple(p.get(PID) for p in ps)==plan
    assert all([n.text or '' for n in p.iter(W+'t')]==ledger[p.get(PID)]['after'] for p in ps)
    changed=0
    opening=next(ps[0].iterancestors(W+'tr'))
    table=opening.getparent()
    assert table.find(W+'tblPr/'+W+'tblCaption').get(W+'val')=='QabliFitch'
    assert [n.get(W+'w') for n in table.findall(W+'tblGrid/'+W+'gridCol')]==['760','175','175','9356']
    assert [p.get(PID) for p in table.iter(W+'p') if p.get(PID)]==list(plan)
    c=opening.findall(W+'tc')
    assert len(c)==3
    border=lambda tc,s: tc.find(W+'tcPr/'+W+'tcBorders/'+W+s)
    assert border(c[1],'right').get(W+'val')=='single'
    rail,stroke=border(c[1],'bottom'),border(c[2],'bottom')
    assert stroke.get(W+'val')=='single'
    if rail.get(W+'val')=='nil':
        rail.attrib.clear()
        rail.attrib.update(stroke.attrib)
        changed+=1
    else:
        assert dict(rail.attrib)==dict(stroke.attrib)
    rows=table.findall(W+'tr')
    assert len(rows)==5
    pivot,wrapper,join=rows[1:4]
    def rowids(row): return tuple(p.get(PID) for p in row.iter(W+'p') if p.get(PID))
    assert rowids(pivot)==(plan[1],) and rowids(wrapper)==plan[2:4] and rowids(join)==(plan[4],)
    captions=[n.get(W+'val') for n in wrapper.iter(W+'tblCaption')]
    assert captions.count('QabliExhaustiveDivision')==1 and captions.count('QabliDivisionBranchProof')==2 and captions.count('QabliDivisionConnector')==2
    trpr=wrapper.find(W+'trPr')
    if trpr is None:
        trpr=ET.Element(W+'trPr')
        wrapper.insert(0,trpr)
    if trpr.find(W+'cantSplit') is None:
        ET.SubElement(trpr,W+'cantSplit')
        changed+=1
    headings=[]
    previous=table.getprevious()
    for key in ('2F0A574B','3F5806D1'):
        while previous is not None and previous.tag==W+'p' and not previous.get(PID):
            assert not ''.join(n.text or '' for n in previous.iter(W+'t')).strip()
            previous=previous.getprevious()
        assert previous is not None and previous.tag==W+'p' and previous.get(PID)==key
        headings.append(previous)
        previous=previous.getprevious()
    chain=headings+[p for row in (opening,pivot,wrapper) for p in row.iter(W+'p')]
    for p in chain:
        prop=p.find(W+'pPr')
        if prop is None:
            prop=ET.Element(W+'pPr')
            p.insert(0,prop)
        keep=prop.find(W+'keepNext')
        if keep is None:
            idx=int(len(prop)>0 and prop[0].tag==W+'pStyle')
            prop.insert(idx,ET.Element(W+'keepNext',{W+'val':'1'}))
            changed+=1
        else:
            assert keep.get(W+'val','1')=='1'
    return changed



def remove_obsolete_d2_subproofs(fork):
    """The positive branch replays the certificates directly; it has no inner split."""
    records = []
    for table in fork.iter(W+'tbl'):
        caption = table.find(W+'tblPr/'+W+'tblCaption')
        if caption is None or caption.get(W+'val') != 'QabliDivisionBranchProof':
            continue
        rr = rows(table)
        if tuple(r['pid'] for r in rr) == ('74130A28', '19798A1C', '66B40519', '23348160'):
            records.append((table, rr))
    assert len(records) == 1
    table, rr = records[0]
    state = tuple((r['depth'], r['opening']) for r in rr)
    assert tuple(r['n'] for r in rr) == (4, 5, 6, 7)
    if state == ((1, True),(1, False),(1, False),(1, False)):
        return 0
    assert state == ((1, True),(2, True),(2, True),(2, False)), state
    assert table.find(W+'tblPr/'+W+'tblW').get(W+'w') == '4646'
    for r in rr[1:]:
        tr = r['tr']
        cs = tr.findall(W+'tc')
        rail = cs[2]
        assert len(cs) == 4 and edges(rail) == {'right'}
        assert all(not (t.text or '').strip() for t in rail.iter(W+'t'))
        tr.remove(rail)
        if r['opening']:
            border = cs[-1].find(W+'tcPr/'+W+'tcBorders/'+W+'bottom')
            assert border is not None
            border.getparent().remove(border)
    assert resize_proof(table, 4646) == 1
    assert tuple((r['depth'],r['opening']) for r in rows(table)) == (
        (1, True),(1, False),(1, False),(1, False))
    return 1


def make_d2_division_continuable(fork):
    """Allow a page break between native proof rows, never inside a row."""
    changes=0
    trpr=fork.find(W+'trPr')
    if trpr is not None:
        cant=trpr.find(W+'cantSplit')
        if cant is not None:
            trpr.remove(cant)
            changes+=1
            if not len(trpr) and not trpr.attrib:
                fork.remove(trpr)
    connectors=[]
    for table in fork.iter(W+'tbl'):
        cap=table.find(W+'tblPr/'+W+'tblCaption')
        if cap is None:
            continue
        cap=cap.get(W+'val')
        if cap=='QabliDivisionConnector':
            connectors.append(table)
        if cap=='QabliDivisionBranchProof':
            for row in table.findall(W+'tr'):
                pr=row.find(W+'trPr')
                if pr is None:
                    pr=ET.Element(W+'trPr')
                    row.insert(0,pr)
                if pr.find(W+'cantSplit') is None:
                    ET.SubElement(pr,W+'cantSplit')
                    changes+=1
    assert len(connectors)==2
    top=list(connectors[0].iter(W+'p'))
    for p in fork.iter(W+'p'):
        if p in top:
            continue
        pr=p.find(W+'pPr')
        if pr is not None:
            keep=pr.find(W+'keepNext')
            if keep is not None:
                pr.remove(keep)
                if not len(pr) and not pr.attrib:
                    p.remove(pr)
                changes+=1
    return changes,top


def keep_nearby_forks_after_m24(root):
    """Keep new claims with their openings and protect adjacent fork junctions."""
    native=Path(__file__).resolve().parents[1]/'review/qabli-one-ordered-native-review.json'
    ledger=json.loads(native.read_text(encoding='utf-8'))['paragraphs']
    tail='04B82EA2'
    if tail not in ledger:
        return 0
    plans={
        '028EEB69':(('3FE9BAFD','04B75D53'),'0983E25E'),
        '45E4BB26':(('72EC735F','74130A28','19798A1C','66B40519','23348160'),'30540BEE'),
    }
    by={p.get(PID):p for p in root.iter(W+'p') if p.get(PID) in ({tail}|plans.keys())}
    assert set(by)==({tail}|plans.keys())
    assert [n.text or '' for n in by[tail].iter(W+'t')]==ledger[tail]['after']
    changes=0
    chain=[]
    def ids(row):
        return tuple(p.get(PID) for p in row.iter(W+'p') if p.get(PID))
    for opening,(branches,merge) in plans.items():
        pivot=next(by[opening].iterancestors(W+'tr'))
        table=pivot.getparent()
        assert table.find(W+'tblPr/'+W+'tblCaption').get(W+'val')=='QabliFitch'
        fork=pivot.getnext()
        assert fork is not None and fork.tag==W+'tr'
        assert ids(pivot)==(opening,) and ids(fork)==branches
        assert ids(fork.getnext())==(merge,)
        captions=[n.get(W+'val') for n in fork.iter(W+'tblCaption')]
        assert captions.count('QabliExhaustiveDivision')==1
        assert captions.count('QabliDivisionConnector')==captions.count('QabliDivisionBranchProof')==2
        if opening in ledger:
            assert [n.text or '' for n in by[opening].iter(W+'t')]==ledger[opening]['after']
        if opening=='45E4BB26' and opening in ledger:
            changes+=remove_obsolete_d2_subproofs(fork)
            n,top=make_d2_division_continuable(fork)
            changes+=n
            chain.extend(pivot.iter(W+'p'))
            chain.extend(top)
            continue
        trpr=fork.find(W+'trPr')
        if trpr is None:
            trpr=ET.Element(W+'trPr')
            fork.insert(0,trpr)
        if trpr.find(W+'cantSplit') is None:
            ET.SubElement(trpr,W+'cantSplit')
            changes+=1
        chain.extend(p for row in (pivot,fork) for p in row.iter(W+'p'))
    heads={
        '61914A61':('1DDF48AD','19F3DBBC'),
        '0482705C':('1B1D2C4D','49394643'),
    }
    section='28E1B679'
    heads['76220D94']=('136FEDDD','4804FDF1')
    heads['69CA0396']=('05F873E0','27821ECF')
    by={p.get(PID):p for p in root.iter(W+'p')
        if p.get(PID) in (set(heads)|{section}|{k for x in heads.values() for k in x})}
    for title,(claim,first) in heads.items():
        start=next(by[first].iterancestors(W+'tbl'))
        assert start.getprevious() is by[claim] and by[claim].getprevious() is by[title]
        chain.extend((by[title],by[claim]))
    if '76220D94' in heads:
        assert by[section].getnext() is by['76220D94']
        chain.append(by[section])
    if '45E4BB26' in ledger:
        title=by['69CA0396']
        pr=title.find(W+'pPr')
        assert pr is not None
        if pr.find(W+'pageBreakBefore') is None:
            prior={'pStyle','keepNext','keepLines'}
            i=0
            while i<len(pr) and ET.QName(pr[i]).localname in prior:
                i+=1
            pr.insert(i,ET.Element(W+'pageBreakBefore',{W+'val':'1'}))
            changes+=1
        adjacent={p.get(PID):p for p in root.iter(W+'p') if p.get(PID) in
                  {'621B2234','45FC10A3','72171EB2'}}
        first=next(adjacent['72171EB2'].iterancestors(W+'tbl'))
        assert first.getprevious() is adjacent['45FC10A3']
        assert adjacent['45FC10A3'].getprevious() is adjacent['621B2234']
        chain.extend((adjacent['621B2234'],adjacent['45FC10A3']))
    for p in chain:
        pr=p.find(W+'pPr')
        if pr is None:
            pr=ET.Element(W+'pPr')
            p.insert(0,pr)
        keep=pr.find(W+'keepNext')
        if keep is None:
            idx=int(bool(len(pr) and pr[0].tag==W+'pStyle'))
            pr.insert(idx,ET.Element(W+'keepNext',{W+'val':'1'}))
            changes+=1
        else:
            assert keep.get(W+'val','1')=='1'
    return changes



def keep_qabli_three_closing_labels(root):
    """Keep each reviewed closing heading with the start of its own note."""
    native = LEDGER.with_name('qabli-one-ordered-native-review.json')
    records = json.loads(native.read_text(encoding='utf-8'))['paragraphs']
    if '676B1C18' not in records:
        return 0
    pairs = {
        '4CBF7151':'676B1C18', '1321C599':'11A6423F',
        '32481F30':'2A017598', '444899B1':'303CEDA6',
        '2C75C4AF':'3D073D13', '59BED106':'0865CC31',
        '445734B0':'608D2950', '2276D90D':'44718C48',
        '531F87B6':'7BA63DFC',
    }
    body = root.find(W+'body')
    by = {p.get(PID):p for p in body.findall(W+'p') if p.get(PID) in pairs}
    assert set(by) == set(pairs)
    changed = 0
    for key,p in by.items():
        assert p.getnext() is not None and p.getnext().tag == W+'p'
        assert p.getnext().get(PID) == pairs[key], key
        title = ''.join(t.text or '' for t in p.iter(W+'t'))
        assert title == ('ملحق الاعتراضات.' if key=='531F87B6' else 'ملحوظة:'), (key,title)
        prop = p.find(W+'pPr')
        if prop is None:
            prop = ET.Element(W+'pPr')
            p.insert(0,prop)
        keep = prop.find(W+'keepNext')
        if keep is None:
            index = int(bool(len(prop) and prop[0].tag==W+'pStyle'))
            prop.insert(index,ET.Element(W+'keepNext',{W+'val':'1'}))
            changed += 1
        else:
            assert keep.get(W+'val','1')=='1', key
    return changed


def keep_qabli_four_closing_answer_label(root):
    """Repair only the orphaned answer label after objection Z."""
    native = LEDGER.with_name("qabli-one-ordered-native-review.json")
    records = json.loads(native.read_text(encoding="utf-8"))["paragraphs"]
    if "76E30073" not in records:
        return 0
    body = root.find(W+"body")
    found = [p for p in body.findall(W+"p") if p.get(PID) == "76E30075"]
    if len(found) != 1:
        raise ValueError("Missing or duplicate Qabli IV answer label")
    label, = found
    preceding, table = label.getprevious(), label.getnext()
    if ("".join(t.text or "" for t in label.iter(W+"t")) != "الجواب:"
            or preceding is None or preceding.get(PID) != "76E30074"
            or table is None or table.tag != W+"tbl"
            or "76E30076" not in {p.get(PID) for p in table.find(W+"tr").iter(W+"p")}):
        raise ValueError("Unexpected Qabli IV closing answer layout")
    pr = label.find(W+"pPr")
    style = pr.find(W+"pStyle")
    if style is None or style.get(W+"val") != "Normal":
        raise ValueError("Qabli IV closing answer label does not have its native style")
    keep = pr.find(W+"keepNext")
    if keep is not None:
        if keep.get(W+"val", "1") != "1":
            raise ValueError("Qabli IV closing answer label explicitly detached")
        return 0
    pr.insert(pr.index(style)+1, ET.Element(W+"keepNext", {W+"val":"1"}))
    return 1


def repair_qabli_four_closing_z_scope(root):
    """A direct pair of schematic evaluations has no single-row hypothesis rail."""
    from hashlib import sha256
    from repair_ooxml_schema_order import patch_xml
    from restore_preclassic_fitch_tables import (QABLI_FOUR_Z_FIRST_SLOT,
                                                QABLI_FOUR_Z_LEGACY, QABLI_FOUR_Z_LINEAR)
    native = LEDGER.with_name("qabli-one-ordered-native-review.json")
    records = json.loads(native.read_text(encoding="utf-8"))["paragraphs"]
    keys = {f"{i:08X}" for i in range(0x76E30076, 0x76E3007C)}
    if not keys.intersection(records):
        return 0
    if not keys.issubset(records):
        raise ValueError("Partial reviewed Qabli IV objection Z carrier")
    body = root.find(W+"body")
    holders = {k: [] for k in keys}
    for p in body.iter(W+"p"):
        if (k := p.get(PID)) in keys:
            holders[k].append(p)
    if any(len(v) != 1 for v in holders.values()):
        raise ValueError("Missing or duplicate reviewed Qabli IV objection Z row")
    table = next(holders["76E30076"][0].iterancestors(W+"tbl"))
    if table.getparent() is not body or table.getprevious().get(PID) != "76E30075":
        raise ValueError("Unexpected Qabli IV objection Z proof position")
    for key, (p,) in holders.items():
        if (next(p.iterancestors(W+"tbl")) is not table
                or [t.text or "" for t in p.iter(W+"t")] != records[key]["after"]):
            raise ValueError(f"Unexpected Qabli IV objection Z row: {key}")

    def digest():
        sample = deepcopy(table)
        for p in sample.iter(W+"p"):
            if (k := p.get(PID)) in keys:
                list(p.iter(W+"t"))[0 if k in QABLI_FOUR_Z_FIRST_SLOT else -1].text = "__PAYLOAD__"
        normalized, *_ = patch_xml(ET.tostring(sample), {})
        return sha256(ET.tostring(ET.fromstring(normalized), method="c14n",
                                   exclusive=True)).hexdigest()
    actual = digest()
    if actual == QABLI_FOUR_Z_LINEAR:
        return 0
    if actual != QABLI_FOUR_Z_LEGACY:
        raise ValueError(f"Unexpected Qabli IV objection Z geometry: {actual}")
    row = next(holders["76E30077"][0].iterancestors(W+"tr"))
    number, rail, payload = row.findall(W+"tc")
    row.remove(rail)
    prop = payload.find(W+"tcPr")
    width = prop.find(W+"tcW")
    width.set(W+"w", "9706")
    prop.insert(prop.index(width)+1, ET.Element(W+"gridSpan", {W+"val":"2"}))
    bottom = prop.find(W+"tcBorders/"+W+"bottom")
    bottom.attrib.clear()
    bottom.set(W+"val", "nil")
    if digest() != QABLI_FOUR_Z_LINEAR:
        raise ValueError("Qabli IV objection Z did not rebuild as the reviewed linear table")
    return 1


def repair_qabli_four_m5_scope(root):
    """Close the strict-relation hypothesis after step 3, not after step 8."""
    native_path = LEDGER.with_name("qabli-one-ordered-native-review.json")
    records = json.loads(native_path.read_text(encoding="utf-8"))["paragraphs"]
    ids = [f"{i:08X}" for i in range(0x76E3003E, 0x76E3004C)]
    if not set(ids).intersection(records):
        return 0
    if not set(ids).issubset(records):
        raise ValueError("Partial reviewed Qabli IV M5 carrier")
    body = root.find(W+"body")
    anchors = [p for p in body.iter(W+"p") if p.get(PID) == ids[0]]
    if len(anchors) != 1:
        raise ValueError("Missing or duplicate Qabli IV M5 carrier")
    table = next(anchors[0].iterancestors(W+"tbl"))
    caption = table.find(W+"tblPr/"+W+"tblCaption")
    if (table.getparent() is not body or caption is None
            or caption.get(W+"val") != "QabliFitch"
            or [c.get(W+"w") for c in table.findall(W+"tblGrid/"+W+"gridCol")]
            != ["760", "175", "9531"]):
        raise ValueError("Unexpected Qabli IV M5 table grid")
    rows = table.findall(W+"tr")
    if len(rows) != len(ids):
        raise ValueError("Unexpected Qabli IV M5 row count")

    def text(p):
        return "".join(n.text or "" for n in p.iter(W+"t"))

    def shape(c):
        props = c.find(W+"tcPr")
        span = props.find(W+"gridSpan")
        sides = props.find(W+"tcBorders")
        return (props.find(W+"tcW").get(W+"w"),
                None if span is None else span.get(W+"val"),
                tuple((ET.QName(s).localname, s.get(W+"val")) for s in sides
                      if s.get(W+"val") != "nil"))

    root_shape = ("9706", "2", ())
    active = ("175", None, (("right", "single"),))
    continuation = ("9531", None, ())
    opening = ("9531", None, (("bottom", "single"),))
    old_profile = {2: opening, 4: opening, 5: continuation, 6: continuation,
                   7: continuation, 8: continuation}
    new_profile = {2: opening, 3: continuation}
    scope_profile = {}
    indic = str.maketrans("0123456789", "٠١٢٣٤٥٦٧٨٩")
    for i, (row, key) in enumerate(zip(rows, ids, strict=True), 1):
        cells = row.findall(W+"tc")
        if (len(cells) not in (2, 3) or text(cells[0]).strip() != str(i).translate(indic)
                or row.find(W+"trPr/"+W+"cantSplit") is None):
            raise ValueError(f"Unexpected Qabli IV M5 number row {i}")
        para = cells[-1].findall(W+"p")
        if (len(para) != 1 or para[0].get(PID) != key
                or [n.text or "" for n in para[0].iter(W+"t")] != records[key]["after"]):
            raise ValueError(f"Unexpected Qabli IV M5 reviewed proof row {i}")
        s = shape(cells[-1])
        if len(cells) == 2:
            if s != root_shape:
                raise ValueError(f"Unexpected unscoped Qabli IV M5 row {i}")
        else:
            spacer = cells[1]
            if (shape(spacer) != active or text(spacer).strip()
                    or spacer.xpath('.//*[@w14:paraId] | .//w:bookmarkStart | .//w:drawing',
                                    namespaces={'w14': PID[1:PID.index('}')],
                                                'w': W[1:-1]})):
                raise ValueError(f"Unexpected Qabli IV M5 rail cell at {i}")
            scope_profile[i] = s
    if scope_profile == new_profile:
        return 0
    if scope_profile != old_profile:
        raise ValueError(f"Unexpected Qabli IV M5 Fitch profile: {scope_profile}")

    r2 = rows[1].findall(W+"tc")
    r3 = rows[2].findall(W+"tc")
    root_props = deepcopy(r3[-1].find(W+"tcPr"))
    later_props = deepcopy(rows[4].findall(W+"tc")[-1].find(W+"tcPr"))
    rows[2].insert(rows[2].index(r3[-1]), deepcopy(r2[1]))
    r3[-1].replace(r3[-1].find(W+"tcPr"), later_props)
    for row in rows[3:8]:
        _, spacer, prose = row.findall(W+"tc")
        row.remove(spacer)
        prose.replace(prose.find(W+"tcPr"), deepcopy(root_props))
    return 6


def repair_qabli_four_m6_scope(root, ledger):
    """Keep the two constructor arguments at the same depth, not nested."""
    native_path = LEDGER.with_name("qabli-one-ordered-native-review.json")
    records = json.loads(native_path.read_text(encoding="utf-8"))["paragraphs"]
    ids = [f"{i:08X}" for i in range(0x76E3004F, 0x76E30058)]
    if not set(ids).intersection(records):
        return 0
    if not set(ids).issubset(records):
        raise ValueError("Partial reviewed Qabli IV M6 carrier")
    body = root.find(W+"body")
    anchors = [p for p in body.iter(W+"p") if p.get(PID) == ids[0]]
    if len(anchors) != 1:
        raise ValueError("Missing or duplicate Qabli IV M6 carrier")
    table = next(anchors[0].iterancestors(W+"tbl"))
    caption = table.find(W+"tblPr/"+W+"tblCaption")
    if (table.getparent() is not body or caption is None
            or caption.get(W+"val") != "QabliFitch"
            or [c.get(W+"w") for c in table.findall(W+"tblGrid/"+W+"gridCol")]
            != ["760", "175", "175", "9356"]):
        raise ValueError("Unexpected Qabli IV M6 table grid")
    rows = table.findall(W+"tr")
    if len(rows) != len(ids):
        raise ValueError("Unexpected Qabli IV M6 row count")

    def text(p):
        return "".join(n.text or "" for n in p.iter(W+"t"))

    def shape(c):
        props = c.find(W+"tcPr")
        span = props.find(W+"gridSpan")
        sides = props.find(W+"tcBorders")
        return (props.find(W+"tcW").get(W+"w"),
                None if span is None else span.get(W+"val"),
                tuple((ET.QName(s).localname, s.get(W+"val")) for s in sides
                      if s.get(W+"val") != "nil"))

    orig = {2: (3, ("9531", "2", (("bottom", "single"),))),
            3: (4, ("9356", None, (("bottom", "single"),))),
            7: (3, ("9531", "2", (("bottom", "single"),)))}
    amended = orig | {3: (3, ("9531", "2", ()))}
    root_shape = (2, ("9706", "3", ()))
    active = ("175", None, (("right", "single"),))
    profile = {}
    indic = str.maketrans("0123456789", "٠١٢٣٤٥٦٧٨٩")
    for i, (row, key) in enumerate(zip(rows, ids, strict=True), 1):
        cells = row.findall(W+"tc")
        if (len(cells) not in (2, 3, 4) or text(cells[0]).strip() != str(i).translate(indic)
                or row.find(W+"trPr/"+W+"cantSplit") is None):
            raise ValueError(f"Unexpected Qabli IV M6 number row {i}")
        para = cells[-1].findall(W+"p")
        expected = records[key]["after"]
        if key == "76E30054" and key in ledger:
            # This exact late review changes only the single proof text slot,
            # after the early native owner has restored the M6 carrier.
            overlay = ledger[key]
            if (len(expected) != 3 or expected[:2] != ["", ""]
                    or overlay["before"] != expected[2]
                    or overlay.get("previous_after") != expected[2]
                    or tokens(overlay["after"]) != tokens(expected[2])):
                raise ValueError("Unexpected Qabli IV M6 row-six review lineage")
            expected = ["", "", overlay["after"]]
        if (len(para) != 1 or para[0].get(PID) != key
                or [n.text or "" for n in para[0].iter(W+"t")] != expected):
            raise ValueError(f"Unexpected Qabli IV M6 reviewed proof row {i}")
        for cell in cells[1:-1]:
            if (shape(cell) != active or text(cell).strip()
                    or cell.xpath('.//*[@w14:paraId] | .//w:bookmarkStart | .//w:drawing',
                                  namespaces={'w14': PID[1:PID.index('}')],
                                              'w': W[1:-1]})):
                raise ValueError(f"Unexpected Qabli IV M6 rail cell at {i}")
        if (s := (len(cells), shape(cells[-1]))) != root_shape:
            profile[i] = s
    if profile == amended:
        return 0
    if profile != orig:
        raise ValueError(f"Unexpected Qabli IV M6 Fitch profile: {profile}")

    r3 = rows[2].findall(W+"tc")
    rows[2].remove(r3[2])
    props = r3[-1].find(W+"tcPr")
    width = props.find(W+"tcW")
    width.set(W+"w", "9531")
    span = ET.Element(W+"gridSpan", {W+"val": "2"})
    props.insert(props.index(width)+1, span)
    bottom = props.find(W+"tcBorders/"+W+"bottom")
    bottom.attrib.clear()
    bottom.set(W+"val", "nil")
    return 1


def repair_qabli_four_m78_scopes(root):
    """Mark the live premises of the two reviewed proofs, preserving their rows."""
    from hashlib import sha256
    from repair_ooxml_schema_order import patch_xml
    native_path = LEDGER.with_name("qabli-one-ordered-native-review.json")
    records = json.loads(native_path.read_text(encoding="utf-8"))["paragraphs"]
    groups = [
        ([f"{i:08X}" for i in range(0x76E3005B, 0x76E30061)],
         "3087d9fa4627570c8de21823661344f143a30e3869deff9fb415c28a3d5879e9",
         "6a5a7287f09091d354a4d3087521af983c4878017b07190b3da0b57e049660c5"),
        ([f"{i:08X}" for i in range(0x76E30064, 0x76E30069)],
         "51b804b2eb3fdd3d6562df84d86c94dcd2821ffceb23802b5411258a1d910707",
         "be5cf720b809d5507b92b0d7e0f716d2ec3a21c83509908062aab86f1e46a585"),
    ]
    keys = {k for ids, _, _ in groups for k in ids}
    if not keys.intersection(records):
        return 0
    if not keys.issubset(records):
        raise ValueError("Partial reviewed Qabli IV M7–M8 carriers")

    def digest(table, ids):
        sample = deepcopy(table)
        for p in sample.iter(W+"p"):
            if p.get(PID) in ids:
                list(p.iter(W+"t"))[-1].text = "__PAYLOAD__"
        # This pass runs just before the normal OpenXML schema ordering pass.
        # Fingerprint a copy in that same schema order, never rewrite live prose.
        normalized, *_ = patch_xml(ET.tostring(sample), {})
        return sha256(ET.tostring(ET.fromstring(normalized), method="c14n",
                                 exclusive=True)).hexdigest()

    body = root.find(W+"body")
    holders = {k: [] for k in keys}
    for p in body.iter(W+"p"):
        if (k := p.get(PID)) in keys:
            holders[k].append(p)
    if any(len(ps) != 1 for ps in holders.values()):
        raise ValueError("Missing or duplicate reviewed Qabli IV M7–M8 row")
    found = []
    for ids, legacy, reviewed in groups:
        p = holders[ids[0]][0]
        table = next(p.iterancestors(W+"tbl"))
        if table.getparent() is not body:
            raise ValueError("Unexpected Qabli IV M7–M8 body position")
        for key in ids:
            node = holders[key][0]
            if (next(node.iterancestors(W+"tbl")) is not table
                    or [t.text or "" for t in node.iter(W+"t")] != records[key]["after"]):
                raise ValueError(f"Unexpected Qabli IV M7–M8 reviewed row at {key}")
        h = digest(table, ids)
        if h not in (legacy, reviewed):
            raise ValueError(f"Unexpected Qabli IV M7–M8 geometry for {ids[0]}: {h}")
        found.append((table, ids, h != reviewed, reviewed))
    (m7, k7, old7, h7), (m8, k8, old8, h8) = found

    donors = [r.findall(W+"tc") for r in m8.findall(W+"tr")]
    rail = donors[1][1]
    line = donors[0][-1].find(W+"tcPr/"+W+"tcBorders/"+W+"bottom")
    changed = 0
    if old7:
        grid = m7.find(W+"tblGrid")
        former = grid.findall(W+"gridCol")[1]
        spacer = deepcopy(former)
        spacer.set(W+"w", "175")
        grid.insert(grid.index(former), spacer)
        former.set(W+"w", "9531")
        for i, row in enumerate(m7.findall(W+"tr")):
            _, prose = row.findall(W+"tc")
            props = prose.find(W+"tcPr")
            width = props.find(W+"tcW")
            if i < 2:
                row.insert(row.index(prose), deepcopy(rail))
                width.set(W+"w", "9531")
                if i == 0:
                    edges = props.find(W+"tcBorders")
                    edges.replace(edges.find(W+"bottom"), deepcopy(line))
            else:
                props.insert(props.index(width)+1, ET.Element(W+"gridSpan", {W+"val": "2"}))
        changed += 1
    if old8:
        row = m8.findall(W+"tr")[2]
        _, prose = row.findall(W+"tc")
        row.insert(row.index(prose), deepcopy(rail))
        props = prose.find(W+"tcPr")
        props.find(W+"tcW").set(W+"w", "9531")
        props.remove(props.find(W+"gridSpan"))
        changed += 1
    if digest(m7, k7) != h7 or digest(m8, k8) != h8:
        raise ValueError("Reviewed Qabli IV M7–M8 scope rebuild lost exact geometry")
    return changed


def keep_reviewed_qabli_five_lam_together(root):
    native = LEDGER.with_name("qabli-one-ordered-native-review.json")
    records = json.loads(native.read_text(encoding="utf-8"))["paragraphs"]
    keys = ("67745EFF", "766D47A2", "5961FA60", "1ECF1DB4", "0AB33A4A",
            "18CFEFB1", "7C2B25B9", "1E5334E7")
    if not set(keys).intersection(records):
        return 0
    assert set(keys) <= records.keys(), "Incomplete L* native review"
    body = root.find(W + "body")
    found = {}
    for p in body.iter(W + "p"):
        pid = p.get(PID)
        if pid in keys:
            assert pid not in found
            found[pid] = p
    assert tuple(found) == keys
    assert all([x.text or "" for x in found[k].iter(W+"t")] == records[k]["after"]
               for k in keys), "Unreviewed L* wording"
    title = found[keys[0]]
    carrier = title.getnext()
    assert title.getparent() is body and carrier.tag == W+"tbl"
    assert carrier.find(W+"tblPr/"+W+"tblCaption").get(W+"val") == "QabliFitch"
    assert tuple(tuple(p.get(PID) for p in tr.iter(W+"p") if p.get(PID))
                 for tr in carrier.findall(W+"tr")) == (
                     keys[1:2], keys[2:3], keys[3:6], keys[6:7], keys[7:])
    pr = title.find(W+"pPr")
    keeps = pr.findall(W+"pageBreakBefore")
    if keeps:
        assert len(keeps) == 1 and keeps[0].get(W+"val","1") == "1"
        return 0
    inds = [i for i,c in enumerate(pr)
            if c.tag in {W+"pStyle",W+"keepNext",W+"keepLines"}]
    pr.insert(max(inds)+1 if inds else 0, ET.Element(W+"pageBreakBefore",{W+"val":"1"}))
    return 1


def apply_nominal_intro_openings(root, manifest):
    """Apply after the canonical intro ledger, which otherwise restores older openings."""
    def ptext(p):
        return "".join(n.text or "" for n in p.iter(W+"t"))
    all_ps = list(root.iter(W+"p"))
    boundaries = [next(i for i,p in enumerate(all_ps) if p.get(PID)==manifest[k])
                  for k in ("boundary_before", "boundary_after")]
    lo,hi = boundaries
    assert lo < hi
    intro = [p for p in all_ps[lo+1:hi] if ptext(p).strip()]
    inv = manifest["opening_inventory"]
    rows = manifest["changed"]
    assert len(intro)==len(inv)==manifest["count_intro"]==271 and len(rows)==130
    assert [p.get(PID) for p in intro]==[r["anchor"] for r in inv]
    ps={p.get(PID):p for p in intro}
    changed=0
    for k,row in rows.items():
        p=ps[k]; old,new=row["old"],row["new"]; a,b,part=row["span"]
        assert old[:a]+part+old[b:]==new and old!=new
        current=ptext(p)
        if current==new:
            continue
        assert current==old,("intro nominal opening exact slot differs",k,current)
        pos=0; found=False
        for node in p.iter(W+"t"):
            t=node.text or ""; end=pos+len(t)
            if pos<=a<b<=end:
                assert not found
                node.text=t[:a-pos]+part+t[b-pos:]; found=True
            pos=end
        assert found and ptext(p)==new,("intro opening left original native text slot",k)
        changed+=1
    for r in inv:
        t=ptext(ps[r["anchor"]]).strip()
        head=re.split(r'(?<=\.)\s+|(?<=؟)\s+',t,maxsplit=1)[0].strip()
        assert head==r["opening"],("intro opening audit mismatch",r["anchor"],head)
        if r["body_opening"] is not None:
            parts=re.split(r'(?<=\.)\s+',t,maxsplit=2)
            assert parts[1].strip()==r["body_opening"],("intro inline body opening mismatch",r["anchor"])
    return changed


def apply_parenthetical_editorial_rows(root, manifest, scopes, *, reverse=False):
    """Apply exactly one explanatory span, without altering text runs or proof boundaries."""
    def ptext(p):
        return "".join(n.text or "" for n in p.iter(W+"t"))
    rows=manifest["changed"]
    assert manifest["counts"]=={"intro":33,"ordinary":8,"proof-explanation":16}
    assert len(rows)==57
    by={p.get(PID):p for p in root.iter(W+"p") if p.get(PID) in rows}
    assert set(by)==set(rows)
    changed=0
    for k,row in rows.items():
        if row["scope"] not in scopes:
            continue
        old,new=row["old"],row["new"]; a,b,part=row["span"]
        assert old[:a]+part+old[b:]==new and old!=new
        assert tokens(old)==tokens(new),("parenthetical may not change formal atoms",k)
        if reverse:
            old,new=new,old; a,b,part=a,a+len(part),row["old"][a:b]
        p=by[k]; current=ptext(p)
        if current==new:
            continue
        # When undoing a previous final pass, historical pre-ledger wording is
        # left to its existing exact guard; all writes require the exact successor.
        if reverse and current!=old:
            continue
        if not reverse and k=="77E90321":
            successor=json.loads(ROUND8_SOURCE.read_text(encoding="utf-8"))["changed"][k]
            assert successor["scope"]=="proof-explanation" and successor["old"]==new
            _,after=round8_native_pair(successor)
            if current==successor["new"]:
                assert [n.text or "" for n in p.iter(W+"t")]==after
                assert "(أي بالنظر إلى صورته العقلية)" in new and "(أي بالنظر إلى صورته العقلية)" in current
                continue
        if not reverse and k=="77E90441":
            from review_round9_overlay import SOURCE as ROUND9_SOURCE, native_pair as round9_native_pair
            successor=json.loads(ROUND9_SOURCE.read_text(encoding="utf-8"))["changed"][k]
            assert successor["scope"]=="proof-explanation" and successor["old"]==new
            _,after=round9_native_pair(successor)
            if current==successor["new"]:
                assert [n.text or "" for n in p.iter(W+"t")]==after
                assert "(من حيث هي مأخوذة مع القيد)" in new and "(من حيث هي مأخوذة مع القيد)" in current
                continue
        if not reverse and k=="77E904C1":
            from review_round11_overlay import SOURCE as ROUND11_SOURCE, native_pair as round11_native_pair
            successor=json.loads(ROUND11_SOURCE.read_text(encoding="utf-8"))["changed"][k]
            assert successor["scope"]=="proof-explanation" and successor["old"]==new
            _,after=round11_native_pair(successor)
            if current==successor["new"]:
                assert [n.text or "" for n in p.iter(W+"t")]==after
                assert "(أي باعتبار اختصاص الظهور بطرف معيّن)" in new and "(أي باعتبار اختصاص الظهور بطرف معيّن)" in current
                continue
        assert current==old,("parenthetical exact predecessor differs",k,current)
        pos=0; found=False
        for node in p.iter(W+"t"):
            t=node.text or ""; end=pos+len(t)
            if pos<=a<b<=end:
                assert not found
                node.text=t[:a-pos]+part+t[b-pos:]; found=True
            pos=end
        assert found and ptext(p)==new,("parenthetical text span changed native run",k)
        changed+=1
    return changed


def apply_front_independence_notice(root, notice):
    """The opening explanation immediately above the terminology table."""
    body=root.find(W+"body")
    by={p.get(PID):p for p in root.iter(W+"p") if p.get(PID)}
    def body_child(p):
        while p.getparent() is not body:
            p=p.getparent()
            assert p is not None
        return p
    after=body_child(by[notice["after"]]);before=body_child(by[notice["before"]])
    assert before.tag==W+"tbl"
    assert "".join(n.text or "" for n in by[notice["after"]].iter(W+"t"))=="توضيح المصطلحات / الرموز الأساسية للتتبع."
    key=notice["para_id"]
    if key in by:
        note=by[key]
        assert note.getparent() is body and note.getprevious() is after and note.getnext() is before
        assert "".join(n.text or "" for n in note.iter(W+"t"))==notice["text"]
        assert note.find(W+"pPr/"+W+"pageBreakBefore") is None
        return 0
    assert after.getnext() is before
    template=by[notice["template"]];note=deepcopy(template)
    note.set(PID,key)
    note.set("{http://schemas.microsoft.com/office/word/2010/wordml}textId","77777777")
    assert not list(note.iter(W+"bookmarkStart")) and not list(note.iter(W+"fldChar"))
    assert not list(note.iter(W+"footnoteReference"))
    nodes=list(note.iter(W+"t"));assert len(nodes)==1
    nodes[0].text=notice["text"]
    pr=note.find(W+"pPr");assert pr.find(W+"pStyle").get(W+"val")=="Normal"
    assert all(pr.find(W+t) is None for t in ("keepNext","keepLines","pageBreakBefore"))
    for i,tag in enumerate(("keepNext","keepLines"),1):pr.insert(i,ET.Element(W+tag))
    pr.find(W+"spacing").set(W+"after","180")
    body.insert(body.index(before),note)
    return 1


def apply(path, ledger):
    from review_intro_project_scale import convert as convert_scope
    scope_intro_replay=convert_scope(path,reverse=True)
    if scope_intro_replay is not None:path.write_bytes(scope_intro_replay.getvalue())
    from review_proof_lexical_style import convert as convert_proof_prose
    proof_replay=convert_proof_prose(path,reverse=True)
    if proof_replay is not None:path.write_bytes(proof_replay.getvalue())
    from review_connected_philosophical_prose import convert as convert_prose
    prose_replay=convert_prose(path,reverse=True)
    if prose_replay is not None:path.write_bytes(prose_replay.getvalue())
    from review_comparative_philosophy_notes import convert as convert_comparative
    comparative_replay=convert_comparative(path,reverse=True)
    if comparative_replay is not None:path.write_bytes(comparative_replay.getvalue())
    from review_kant_photo import apply_file as apply_kant_photo
    apply_kant_photo(path,reverse=True)
    with ZipFile(path) as src:
        root = ET.fromstring(src.read(DOCUMENT), ET.XMLParser(huge_tree=True))
        from review_frontmatter_notice import apply as apply_frontmatter_notice
        from review_detailed_index_columns import apply as apply_detailed_index_columns
        from review_system_terminology import apply as apply_system_terminology, deployed as system_terminology_deployed
        terms_replay=apply_system_terminology(root,reverse=True) if system_terminology_deployed(root) else 0
        front_replay=apply_frontmatter_notice(root,reverse=True)
        columns_replay=apply_detailed_index_columns(root,reverse=True)
        nominal = json.loads(LEDGER.with_name("intro-nominal-openings-review.json").read_text(encoding="utf-8"))
        parentheticals = json.loads(LEDGER.with_name("parenthetical-editorial-review.json").read_text(encoding="utf-8"))
        from review_authorial_scope_recovery import apply as apply_authorial_scope
        apply_authorial_scope(root,reverse=True)
        from review_q34_intro_author_voice import apply as apply_q34_intro_voice
        apply_q34_intro_voice(root,reverse=True)
        from review_author_style_safe17 import apply as apply_author_style
        apply_author_style(root,reverse=True)
        apply_intro_drop_cap(root,reverse=True)
        from review_newton_method import apply as apply_newton_method
        apply_newton_method(root,reverse=True)
        from review_intro_jabri_critique import apply as apply_jabri_critique
        apply_jabri_critique(root,reverse=True)
        from review_title_list import apply as apply_title_list
        apply_title_list(root,reverse=True)
        from review_kant_portrait import apply as apply_kant_portrait
        apply_kant_portrait(root,reverse=True)
        from review_prior_logic_syllogism_objection import apply_prior_logic_syllogism
        # An early source reconstruction may not contain local note packets yet.
        # Remove only an actually installed objection/signal; the forward pass
        # below validates its precise boundary after packet publication.
        apply_prior_logic_syllogism(root,reverse=True)
        apply_round12(root,"body",reverse=True)
        from review_q28_geometry import apply_geometry as apply_q28_geometry
        from review_q29_geometry import apply_geometry as apply_q29_geometry
        apply_q28_geometry(root,reverse=True)
        apply_q29_geometry(root,reverse=True)
        apply_round11(root,"body",reverse=True)
        apply_q24_q25_geometry(root,reverse=True)
        apply_round10(root,"body",reverse=True)
        apply_round9(root,"body",reverse=True)
        apply_q20_page_flow(root,reverse=True)
        apply_round8(root,"body",reverse=True)
        apply_prelude(root,reverse=True,canonical_entry=True)
        apply_genus_signal(root,reverse=True)
        apply_comparison(root,reverse=True)
        apply_differentiation_intro(root,reverse=True)
        apply_differentiation_return(root,reverse=True)
        apply_round7(root,"body",reverse=True)
        apply_round6(root,reverse=True)
        restore_qabli6_row12_geometry(root)
        restore_qabli6_page_geometry(root)
        apply_round4(root,reverse=True)
        apply_round3(root,reverse=True)
        apply_round2(root,"body",reverse=True,canonical_entry=True)
        apply_round1(root,"body",reverse=True,prior_ledger=ledger)
        apply_parenthetical_editorial_rows(root, parentheticals, {"intro","ordinary"}, reverse=True)
        seen = set()
        changed = 0
        toc_heading = None
        for p in root.iter(W + "p"):
            key = p.get(PID)
            if key not in ledger:
                continue
            if key == "77A20008" or key in seen:
                raise ValueError(f"Protected or duplicate paragraph {key}")
            seen.add(key)
            if key == REVIEWED_TOC_HEADING:
                toc_heading = p
            nodes = [t for t in p.iter(W + "t") if t.text]
            current = "".join(t.text for t in nodes)
            before, after = (ledger[key][field] for field in ("before", "after"))
            previous = ledger[key].get("previous_after", before)
            if any(tokens(before) != tokens(t) for t in (after, previous)):
                raise ValueError(f"Number, formula or quotation changed in {key}")
            if current == after:
                continue
            successor=nominal["changed"].get(key)
            if successor is not None and successor["old"]==after and current==successor["new"]:
                continue
            if current not in (before, previous):
                raise ValueError(f"Review changed source at {key} before applying this edit")
            if len(nodes) == 1:
                nodes[0].text = after
            elif len(nodes) == 2 and (re.fullmatch(r"\d+\s+", nodes[0].text) or key == "7F86FEE8") and after.startswith(nodes[0].text):
                nodes[1].text = after[len(nodes[0].text):]
            elif key == REVIEWED_TOC_HEADING and len(nodes) == 3 and nodes[-1].text == ".":
                nodes[0].text, nodes[1].text = "في التعريفات، ", "وخصوصًا في البابين الأول والثاني"
            else:
                raise ValueError(f"Run layout changed at {key}")
            if "".join(t.text for t in nodes) != after:
                raise ValueError(key)
            changed += 1
        if seen != set(ledger):
            raise ValueError(f"Missing paragraphs {sorted(set(ledger) - seen)}")
        toc_changed = toc_heading is not None and sync_reviewed_toc_caption(
            root, toc_heading, ledger[REVIEWED_TOC_HEADING])
        geometry = repair_reviewed_qabli_fitch(root)
        division_flow = keep_reviewed_m11_m12_forks(root) or 0
        division_flow += repair_m14_continuous_scope(root)
        division_flow += repair_m18_continuous_scope(root)
        division_flow += keep_m20_reviewed_fork(root)
        division_flow += repair_m21_carrier(root)
        division_flow += keep_nearby_forks_after_m24(root)
        division_flow += keep_qabli_three_closing_labels(root)
        division_flow += keep_qabli_four_closing_answer_label(root)
        division_flow += repair_qabli_four_closing_z_scope(root)
        division_flow += repair_qabli_four_m5_scope(root)
        division_flow += repair_qabli_four_m6_scope(root,ledger)
        division_flow += repair_qabli_four_m78_scopes(root)
        division_flow += keep_reviewed_qabli_five_lam_together(root)
        round5_proof_changed=apply_round5(root,"proof-explanation")
        round7_proof_changed=apply_round7(root,"proof-explanation")
        round8_proof_changed=apply_round8(root,"proof-explanation")
        round9_proof_changed=apply_round9(root,"proof-explanation")
        round10_proof_changed=apply_round10(root,"proof-explanation")
        round11_proof_changed=apply_round11(root,"proof-explanation")
        round12_proof_changed=apply_round12(root,"proof-explanation")
        proof_parentheticals = apply_parenthetical_editorial_rows(root, parentheticals, {"proof-explanation"})
        round1_proof_changed=apply_round1(root,"proof-explanation")
        round2_proof_changed=apply_round2(root,"proof-explanation")
        appendix_changed = publish_proof_explanations(root)
        genus_signal_changed=apply_genus_signal(root)
        changed+=genus_signal_changed
        print("Ordinary Q8 Ibn Taymiyya genus/differentia signal:",genus_signal_changed)
        nominal_changed = apply_nominal_intro_openings(root, nominal)
        changed += nominal_changed
        prose_parentheticals = apply_parenthetical_editorial_rows(root, parentheticals, {"intro","ordinary"})
        changed += prose_parentheticals + proof_parentheticals
        differentiation_intro=apply_differentiation_intro(root)
        differentiation_comparison=apply_comparison(root)
        front_notice=apply_front_independence_notice(root,parentheticals["front_notice"])
        changed+=front_notice
        round1_body_changed=apply_round1(root,"body")
        round2_body_changed=apply_round2(root,"body")
        round3_body_changed=apply_round3(root)
        round4_body_changed=apply_round4(root)
        round6_body_changed=apply_round6(root)
        round7_body_changed=apply_round7(root,"body")
        round8_body_changed=apply_round8(root,"body")
        round9_body_changed=apply_round9(root,"body")
        round10_body_changed=apply_round10(root,"body")
        round11_body_changed=apply_round11(root,"body")
        q29_geometry=apply_q29_geometry(root)
        q28_geometry=apply_q28_geometry(root)
        round12_body_changed=apply_round12(root,"body")
        q24_q25_geometry=apply_q24_q25_geometry(root)
        q20_page_flow=apply_q20_page_flow(root)
        differentiation_return=apply_differentiation_return(root)
        syllogism_objection_review=apply_prior_logic_syllogism(root)
        changed+=len(syllogism_objection_review)
        print("Anonymous syllogism objection and ordinary signal:",len(syllogism_objection_review))
        prelude_review=apply_prelude(root)
        round4_geometry_changed=apply_qabli6_page_geometry(root)
        round5_row12_geometry=apply_qabli6_row12_geometry(root)
        changed+=len(round4_body_changed)+round4_geometry_changed+len(round5_proof_changed)+round5_row12_geometry+len(round6_body_changed)+len(round7_body_changed)+len(round7_proof_changed)+differentiation_intro+differentiation_return
        changed+=len(prelude_review)+differentiation_comparison
        print("Leibniz and Descartes substantive comparisons:",differentiation_comparison)
        print("First-section prelude (all four paragraphs):",len(prelude_review))
        print("Differentiation introduction and reciprocal W7 note:",differentiation_intro,differentiation_return)
        changed+=len(round8_body_changed)+len(round8_proof_changed)+q20_page_flow
        print("Q20 exact page-flow/root-rail corrections:",q20_page_flow)
        changed+=len(round12_body_changed)+len(round12_proof_changed)+q28_geometry+q29_geometry
        print("Round 12 review:",len(round12_body_changed),"body;",len(round12_proof_changed),"signals")
        changed+=len(round11_body_changed)+len(round11_proof_changed)
        print("Round 11 review:",len(round11_body_changed),"body;",len(round11_proof_changed),"signals")
        changed+=len(round10_body_changed)+len(round10_proof_changed)+q24_q25_geometry
        print("Round 10 review:",len(round10_body_changed),"body;",len(round10_proof_changed),"signals; geometry",q24_q25_geometry)
        changed+=len(round9_body_changed)+len(round9_proof_changed)
        print("Round 9 review:",len(round9_body_changed),"body;",len(round9_proof_changed),"signals")
        print("Round 8 review:",len(round8_body_changed),"body;",len(round8_proof_changed),"signals")
        print("Round 7 review:",len(round7_body_changed),"body;",len(round7_proof_changed),"signals")
        print("Round 6 Q16–Q17 and late Qabli VI review:",len(round6_body_changed),"body")
        print("Round 5 Qabli VI row12 page rows:",round5_row12_geometry)
        print("Round 5 Q13–Q15 proof explanations:",len(round5_proof_changed),"signals")
        print("Round 4 Qabli VI review:",len(round4_body_changed),"body; page rows",round4_geometry_changed)
        changed+=len(round3_body_changed)
        print("Round 3 Q13–Q15 review:",len(round3_body_changed),"body")
        changed+=len(round2_body_changed)+len(round2_proof_changed)
        changed+=len(round1_body_changed)+len(round1_proof_changed)
        print("Round 2 Q12/preliminary review:",len(round2_body_changed),"body;",len(round2_proof_changed),"signals")
        print("Round 1 Q12/preliminary review:",len(round1_body_changed),"body;",len(round1_proof_changed),"signals")
        print("Opening independence notice:",front_notice,"updated")
        print("Explanatory parentheticals:", prose_parentheticals + proof_parentheticals, "updated; 57 exact slots checked")
        print("Introduction nominal openings:", nominal_changed, "updated; 271 checked")
        drop_cap=apply_intro_drop_cap(root)
        changed+=drop_cap
        print("Native intro drop cap:",drop_cap)
        kant_portrait=apply_kant_portrait(root)
        changed+=kant_portrait
        print("Native Kant Braille portrait:",kant_portrait)
        title_list=apply_title_list(root)
        changed+=title_list
        print("Uniform Arabic title list:",title_list)
        jabri_critique=apply_jabri_critique(root)
        changed+=jabri_critique
        print("Authorial introductory critique:",jabri_critique)
        newton_method=apply_newton_method(root)
        changed+=newton_method
        print("Newton methodological comparison:",newton_method)
        q34_intro_voice=apply_q34_intro_voice(root)
        changed+=q34_intro_voice
        author_style=apply_author_style(root)
        changed+=len(author_style)
        print("Author style-only corrections:",len(author_style))
        recovered=apply_authorial_scope(root)
        changed+=len(recovered)
        print("Authorial scope recovery:",recovered)
        from check_claim_integrity_batch import verify_frozen_claims
        print("Claim integrity batch gate:",json.dumps(verify_frozen_claims(root),ensure_ascii=False))
        # Reapply only overlays present on standalone re-edits of an official
        # Word. Fresh publishing installs this navigation after structural
        # checks, using exact reversible XML and source references.
        frontmatter=apply_frontmatter_notice(root) if front_replay else 0
        columns=apply_detailed_index_columns(root) if columns_replay else 0
        terms=apply_system_terminology(root) if terms_replay else 0
        changed+=frontmatter+columns+terms
        if not changed and not toc_changed and not appendix_changed and not (geometry and geometry["changed"]) and not division_flow:
            return 0
        tmp = path.with_suffix(".paragraphs.tmp")
        with ZipFile(tmp, "w") as out:
            for item in src.infolist():
                data = (ET.tostring(root, encoding="UTF-8", xml_declaration=True, standalone=True)
                        if item.filename == DOCUMENT else src.read(item))
                out.writestr(copy(item), data)
    with ZipFile(tmp) as out:
        if out.testzip() is not None:
            raise ValueError("Word package failed CRC check")
    tmp.replace(path)
    photo=apply_kant_photo(path)
    changed+=photo
    print("Author-supplied Kant photograph:",photo)
    if comparative_replay is not None:
        updated=convert_comparative(path)
        assert updated is not None
        path.write_bytes(updated.getvalue())
    if prose_replay is not None:
        updated=convert_prose(path)
        assert updated is not None
        path.write_bytes(updated.getvalue())
    if proof_replay is not None:
        updated=convert_proof_prose(path)
        assert updated is not None
        path.write_bytes(updated.getvalue())
    if scope_intro_replay is not None:
        updated=convert_scope(path)
        assert updated is not None
        path.write_bytes(updated.getvalue())
    if geometry is not None:
        print("Reviewed Qabli Fitch", json.dumps(geometry, ensure_ascii=False))
    return changed


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("docx", type=Path)
    args = parser.parse_args()
    records = json.loads(LEDGER.read_text(encoding="utf-8"))
    print("Introduction and preliminaries", apply(args.docx, records), "updated of", len(records))
