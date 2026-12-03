from pathlib import Path
from zipfile import ZipFile
from xml.etree import ElementTree as ET
from io import BytesIO
import subprocess
import json

parent="35bc83bac4f39ff46024af13d303622b9218680e"
child="e617ddcdc5aa3b2f20d634825c3adf99f7606dd3"
assert subprocess.check_output(["git","rev-parse",child+"^1"],text=True).strip()==parent
subprocess.run(["git","merge-base","--is-ancestor",child,"HEAD"],check=True)
w="{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
w14="{http://schemas.microsoft.com/office/word/2010/wordml}"
phrase="فإن كان تقدم ظهور المادة تقدمًا في القوام وحده لم يلزم من مجرد هذه الرتبة سبق عدم حصول العقد"
def read(rev):
    data=subprocess.check_output(["git","show",rev+":edits/r2-reviewed.docx"])
    with ZipFile(BytesIO(data)) as z:
        root=ET.fromstring(z.read("word/document.xml"))
    paras=[p for p in root.iter(w+"p") if p.attrib.get(w14+"paraId")=="379E6B07"]
    assert len(paras)==1
    return "".join(t.text or "" for t in paras[0].iter(w+"t"))
before,after=read(parent),read(child)
assert before.count(phrase)==0
assert after.count(phrase)==1
print("Verified historical written-judgment witness: ordered commits, same paragraph, occurrence counts 0 and 1")
Path("review/recorded-change-witness.json").write_text(json.dumps({"parent":parent,"child":child,"para_id":"379E6B07","assertion":phrase,"before":before,"after":after,"counts":[0,1]},ensure_ascii=False,indent=2)+"\n")
