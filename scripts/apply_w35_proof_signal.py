#!/usr/bin/env python3
"""Source-bound standalone proof note for canonical Wasl 35, section IV only."""
from hashlib import sha256
from pathlib import Path
import json
import re

from lxml import etree as E

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "review/w35-proof-signal-cites.json"
MANIFEST_SHA256 = "a3b88bcf124b7c009db9c596dee64dfcc6384987d6a2fc15ee50ae7afbacd51b"
W = "{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
M = "{http://schemas.openxmlformats.org/officeDocument/2006/math}"
PID = "{http://schemas.microsoft.com/office/word/2010/wordml}paraId"
TITLE_ID, BODY_ID = "78803500", "78803501"
START, SECTION, SECTION_END = "7576D546", "75EEFCDC", "41DF1762"
LAST, CONTEXT, CONTEXT_END, NEXT = "602084BF", "57A7A3F6", "339A8889", "73DA6216"
WARRANTS = {
    "595E9BB7": ("٧٨", "484a40734638bf6ace68ddfeadc369011a841c2369d386e477de2fec511c81df"),
    "203C09C4": ("٨٠", "a5807776582ae9e239ac68dcdd82dae1bbc0db1706f078d5bbc0ca783d1f630c"),
    "15F105B0": ("٨٢", "4b7f13d07ba254fb5e0b06cfb82a402221fec5c3cb751a8c137f690a24145b01"),
    "6ADC79CC": ("٨٥", "556e2c8040c3e49eb7da2b5c183345f21a39df9404b90e5dd58352663414abc1"),
}
CITES = ["٧٨", "٨٠", "٨٢", "٨٥", "٨٥"]


def text(p):
    return "".join(n.text or "" for n in p.iter() if n.tag in (W + "t", M + "t")).strip()


def manifest():
    raw = MANIFEST.read_bytes()
    if sha256(raw).hexdigest() != MANIFEST_SHA256:
        raise ValueError("W35 proof-note source digest differs")
    d = json.loads(raw)
    if (set(d) != {"version", "scope", "sections"} or d["version"] != 1 or
        d["scope"] != {"start_para_id": START, "end_para_id": CONTEXT} or
        len(d["sections"]) != 1):
        raise ValueError("W35 proof-note scope differs")
    row = d["sections"][0]
    if (set(row) != {"unit_para_id", "before", "title", "paras", "sources"} or
        (row["unit_para_id"], row["before"], row["title"]) != (START, CONTEXT, "إشارة - برهان") or
        row["sources"] != list(WARRANTS) or len(row["paras"]) != 1):
        raise ValueError("W35 proof-note identity differs")
    h, p = row["title"], row["paras"][0]
    if re.findall(r"\(راجع الخطوة ([٠-٩]+)\)",p) != CITES or p.count("راجع") != 5:
        raise ValueError("W35 proof-note immediate source references differ")
    return h, p


def value(parent, name, val):
    return E.SubElement(parent, W + name, {W + "val": val})


def paragraph(pid, wording):
    heading = pid == TITLE_ID
    node = E.Element(W + "p", {PID: pid})
    pp = E.SubElement(node, W + "pPr")
    value(pp, "pStyle", "Heading3" if heading else "Normal")
    if heading:
        for name, val in (("keepNext", "1"), ("keepLines", "1"), ("pageBreakBefore", "0")):
            value(pp, name, val)
    value(pp, "bidi", "1")
    value(pp, "snapToGrid", "0")
    E.SubElement(pp, W + "spacing", {W + "before": "90" if heading else "0",
                                    W + "after": "30" if heading else "0",
                                    W + "line": "270" if heading else "280",
                                    W + "lineRule": "auto"})
    E.SubElement(pp, W + "ind", {W + k: "0" for k in ("left", "right", "firstLine")})
    value(pp, "jc", "center")
    if not heading:
        value(pp, "outlineLvl", "9")
    r = E.SubElement(node, W + "r")
    rp = E.SubElement(r, W + "rPr")
    font, sz, bold = ("A Jannat LT", "30", "1") if heading else ("Lotus Light", "28", "0")
    E.SubElement(rp, W + "rFonts", {W + k: font for k in ("ascii", "hAnsi", "cs", "eastAsia")})
    for name, val in (("b", bold), ("bCs", bold), ("sz", sz), ("szCs", sz), ("rtl", "1")):
        value(rp, name, val)
    E.SubElement(rp, W + "lang", {W + "val": "ar-SA", W + "bidi": "ar-SA"})
    E.SubElement(r, W + "t").text = wording
    return node


def examine(root, expect=None):
    body = root.find(W + "body")
    wanted = {START, SECTION, SECTION_END, LAST, CONTEXT, CONTEXT_END, NEXT,
              TITLE_ID, BODY_ID, *WARRANTS}
    ids = {}
    for p in root.iter(W + "p"):
        k = p.get(PID)
        if k not in wanted:
            continue
        if k in ids:
            raise ValueError(("W35 duplicate control identity", k))
        ids[k] = p
    core = (START, SECTION, *WARRANTS, SECTION_END, LAST, CONTEXT, CONTEXT_END, NEXT)
    if list(k for k in ids if k not in (TITLE_ID,BODY_ID)) != list(core):
        raise ValueError("W35 local proof, neighboring title, or insertion order differs")
    for k in (START,LAST,CONTEXT,CONTEXT_END,NEXT):
        if ids[k].getparent() is not body:
            raise ValueError(("W35 anchor is not an independent body paragraph",k))
    if [text(ids[k]) for k in (START, CONTEXT, NEXT)] != ["الوصل ٣٥", "إشارة", "الوصل ٣٦"]:
        raise ValueError("W35 or W36 exact boundary identity differs")
    for k, (_, expected) in WARRANTS.items():
        if sha256(text(ids[k]).encode()).hexdigest() != expected:
            raise ValueError(("W35 direct proof source text differs", k))
    end, fence = body.index(ids[LAST]), body.index(ids[CONTEXT])
    for p in body[end + 1:fence]:
        if p.tag != W + "p" or p.find(".//" + W + "sectPr") is not None:
            raise ValueError("W35 insertion interval has a foreign structure")
        if p.get(PID) in (TITLE_ID, BODY_ID):
            continue
        if text(p):
            raise ValueError("W35 insertion interval has been occupied")
    owned = [k for k in (TITLE_ID,BODY_ID) if k in ids]
    if owned and len(owned)!=2 or expect is not None and bool(owned)!=expect:
        raise ValueError("W35 proof-note ownership is inconsistent")
    return body,ids,bool(owned)


def exact_shape(node, expected):
    # Serializer property order can differ before the stock OOXML repair,
    # but no settings/children/attributes other than the exact generated ones
    # may be acquired on an idempotent rerun.
    if node.tag!=expected.tag or dict(node.attrib)!=dict(expected.attrib) or node.text!=expected.text:
        return False
    children=list(node); reference=list(expected)
    if node.tag in (W+"pPr",W+"rPr"):
        if len({n.tag for n in children})!=len(children):
            return False
        children.sort(key=lambda n:n.tag);reference.sort(key=lambda n:n.tag)
    return len(children)==len(reference) and all(exact_shape(a,b) for a,b in zip(children,reference))


def verify(root):
    _,ids,_=examine(root,True)
    h,p=ids[TITLE_ID],ids[BODY_ID]
    if h.getparent() is not ids[CONTEXT].getparent() or h.getnext() is not p or p.getnext() is not ids[CONTEXT]:
        raise ValueError("W35 proof note is not immediately before its contextual note")
    for n,word in zip((h,p),manifest()):
        if not exact_shape(n,paragraph(n.get(PID),word)):
            raise ValueError(("W35 proof-note generated text or native shape differs",n.get(PID)))
    return {"ids":[TITLE_ID,BODY_ID],"before":CONTEXT,"sources":list(WARRANTS),
            "manifest_sha256":MANIFEST_SHA256,"section":"IV"}


def take_out_for_stock_layout(root):
    body, ids, owned=examine(root)
    if owned:
        verify(root)
        for k in (TITLE_ID,BODY_ID): body.remove(ids[k])


def place_after_stock_layout(root):
    _,ids,_=examine(root,False)
    for k,word in zip((TITLE_ID,BODY_ID),manifest()):
        ids[CONTEXT].addprevious(paragraph(k,word))
    return verify(root)
