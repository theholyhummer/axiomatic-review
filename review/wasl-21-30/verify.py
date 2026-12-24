"""Run from the repository root with Python 3 and lxml."""
import json, subprocess, hashlib, collections, io, zipfile
from pathlib import Path
from lxml import etree as ET
base = "43014efddecc7c723f61e2c2bdbc867f72c866fb"
doc = "edits/r2-reviewed.docx"
w = "{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
pid = "{http://schemas.microsoft.com/office/word/2010/wordml}paraId"
xml = "word/document.xml"
folder = Path(__file__).parent
rows = [json.loads(s) for s in (folder/"inventory.jsonl").read_text().splitlines()]
assert len(rows) == 3651 and len({r["id"] for r in rows if r["text"]}) == 2464
assert all(r["id"] for r in rows if r["text"])
old = zipfile.ZipFile(io.BytesIO(subprocess.check_output(["git","show",base+":"+doc])))
new = zipfile.ZipFile(doc)
assert old.namelist() == new.namelist()
assert all(old.read(n)==new.read(n) for n in old.namelist() if n!=xml)
def check(archive, key):
    root = ET.fromstring(archive.read(xml))
    ps = list(root.iter(w+"p"))
    for row in rows:
        i = row["index"]
        p = ps[i]
        assert p.get(pid) == row["id"]
        t = "".join(x.text or "" for x in p.iter(w+"t")).strip()
        assert hashlib.sha256(t.encode()).hexdigest()==row[key], i
        if row["stage"] == "draft":
            for x in p.iter(w+"t"):
                x.text = "x"
                x.attrib.pop("{http://www.w3.org/XML/1998/namespace}space",None)
        if i==41514:
            for x in list(p.iter(w+"pPr"))+list(p.iter(w+"rPr")):
                if x.getparent() is not None: x.getparent().remove(x)
    return hashlib.sha256(ET.tostring(root)).digest()
assert check(old,"sha256")==check(new,"after_sha256")
print(collections.Counter(r["unit"] for r in rows if r["stage"]=="draft"))
for f in folder.glob("scores-*.json"):
    scores = json.loads(f.read_text())
    for r in rows:
        if not r["text"]: continue
        for stage, key in [("before","sha256"),("after","after_sha256")]:
            assert scores[stage][r["id"]]["sha256"] == r[key]
    print(scores["model"],len(scores["after"]))
