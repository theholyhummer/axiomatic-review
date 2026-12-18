"""Apply only the reviewed changes to the final Arabic text, before Word checks."""
import argparse
import json
import re
from copy import copy
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as ET

W = "{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
PID = "{http://schemas.microsoft.com/office/word/2010/wordml}paraId"
DOCUMENT = "word/document.xml"
LEDGER = Path(__file__).resolve().parents[1] / "review/intro-qabli-paragraphs.json"


def tokens(text):
    return re.findall(r"\d+|[A-Za-z]+|[¬∧∨→⊥∀∃⊢↔*Γφ=≠]|«[^»]+»", text)


def apply(path, ledger):
    with ZipFile(path) as src:
        root = ET.fromstring(src.read(DOCUMENT), ET.XMLParser(huge_tree=True))
        seen = set()
        changed = 0
        for p in root.iter(W + "p"):
            key = p.get(PID)
            if key not in ledger:
                continue
            if key == "77A20008" or key in seen:
                raise ValueError(f"Protected or duplicate paragraph {key}")
            seen.add(key)
            nodes = [t for t in p.iter(W + "t") if t.text]
            current = "".join(t.text for t in nodes)
            before, after = (ledger[key][field] for field in ("before", "after"))
            if tokens(before) != tokens(after):
                raise ValueError(f"Number, formula or quotation changed in {key}")
            if current == after:
                continue
            if current != before:
                raise ValueError(f"Review changed source at {key} before applying this edit")
            if len(nodes) == 1:
                nodes[0].text = after
            elif len(nodes) == 2 and (re.fullmatch(r"\d+\s+", nodes[0].text) or key == "7F86FEE8") and after.startswith(nodes[0].text):
                nodes[1].text = after[len(nodes[0].text):]
            elif key == "3CDC7503" and len(nodes) == 3 and nodes[-1].text == ".":
                nodes[0].text, nodes[1].text = "في التعريفات، ", "وخصوصًا في البابين الأول والثاني"
            else:
                raise ValueError(f"Run layout changed at {key}")
            if "".join(t.text for t in nodes) != after:
                raise ValueError(key)
            changed += 1
        if seen != set(ledger):
            raise ValueError(f"Missing paragraphs {sorted(set(ledger) - seen)}")
        if not changed:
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
    return changed


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("docx", type=Path)
    args = parser.parse_args()
    records = json.loads(LEDGER.read_text(encoding="utf-8"))
    print("Introduction and preliminaries", apply(args.docx, records), "updated of", len(records))
