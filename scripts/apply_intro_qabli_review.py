"""Apply only the reviewed changes to the final Arabic text, before Word checks."""
import argparse
import json
import re
from copy import copy
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as ET
from reviewed_qabli_fitch import repair_reviewed_qabli_fitch
from proof_explanation_appendix import publish as publish_proof_explanations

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


def apply(path, ledger):
    with ZipFile(path) as src:
        root = ET.fromstring(src.read(DOCUMENT), ET.XMLParser(huge_tree=True))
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
        appendix_changed = publish_proof_explanations(root)
        if not changed and not toc_changed and not appendix_changed and not (geometry and geometry["changed"]):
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
    if geometry is not None:
        print("Reviewed Qabli Fitch", json.dumps(geometry, ensure_ascii=False))
    return changed


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("docx", type=Path)
    args = parser.parse_args()
    records = json.loads(LEDGER.read_text(encoding="utf-8"))
    print("Introduction and preliminaries", apply(args.docx, records), "updated of", len(records))
