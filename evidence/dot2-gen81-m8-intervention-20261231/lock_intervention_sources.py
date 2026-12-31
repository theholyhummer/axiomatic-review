from pathlib import Path
import zipfile, hashlib, json
from lxml import etree as E
base=Path("recovery/GEN80/restore/D1-GEN80-basis/01-CANONICAL-CURRENT-GEN80.docx")
current=Path("recovery/GEN80/restore/D2-current/01-D2-CURRENT-GEN81.docx")
out=Path("recovery/GEN80/d2-q5-m8-intervention/Q5-M8-INTERVENTION-SOURCE-LOCKS.json")
ns={"w":"http://schemas.openxmlformats.org/wordprocessingml/2006/main","w14":"http://schemas.microsoft.com/office/word/2010/wordml"}
pid="{"+ns["w14"]+"}paraId"; wid="{"+ns["w"]+"}id"
def h(b): return hashlib.sha256(b).hexdigest()
def text(p): return "".join(p.xpath(".//w:t/text()",namespaces=ns))
def get(p):
    with zipfile.ZipFile(p) as z:
        xml=E.fromstring(z.read("word/document.xml"))
        paras=xml.xpath("//w:p",namespaces=ns)
        notes=E.fromstring(z.read("word/footnotes.xml"))
        byid={}
        for i,x in enumerate(paras):
            a=x.get(pid)
            if a:
                if a in byid: raise RuntimeError("duplicate "+a)
                byid[a]=(i,x)
        noteids={n.get(wid):n for n in notes.xpath("//w:footnote",namespaces=ns)}
        return paras,byid,noteids
def row(ps,i,x):
    t=text(x)
    return {"index":i,"text":t,"sha256_text":h(t.encode()),"sha256_xml":h(E.tostring(x,method="c14n",exclusive=True)),"prev_context":[{"paraId":p.get(pid),"text":text(p),"sha256":h(text(p).encode())} for p in ps[max(0,i-2):i]],"next_context":[{"paraId":p.get(pid),"text":text(p),"sha256":h(text(p).encode())} for p in ps[i+1:i+3]],"footnotes":[e.get(wid) for e in x.xpath(".//w:footnoteReference",namespaces=ns)]}
bp,b,n=get(base); cp,c,cn=get(current)
ranges={
 "Q0-tool-witness-not-M8-assumed":[(640,655)],
 "Q1-direct-witness":[(1142,1169)],
 "Q2-material-status-specific-grants":[(2670,2679),(2715,2725),(2799,2806),(2839,2850),(2866,2873),(2916,2926),(3305,3366)],
 "Q3-actual-prior-and-material":[(6169,6193),(6694,6696)],
 "Q4-local-witness-preservation-admission-and-generated":[(6708,6720),(6801,6838),(6855,6902)],
 "Q5-H-N-A-M1":[(7101,7143),(7272,7375)],
 "Q5-field-intervention":[(7427,7431),(7535,7573)],
 "Q5-M8-full-core":[(7597,7680)],
 "Q5-M13-operative-law-distinction":[(7866,7895)]
}
records=[]; flags={}; notes=set(); seen=set()
for role,sections in ranges.items():
    for lo,hi in sections:
        for i in range(lo,hi+1):
            x=bp[i]; a=x.get(pid)
            if not a: continue
            if a in seen: continue
            seen.add(a)
            br=row(bp,i,x); notes.update(br["footnotes"])
            cr=row(cp,*c[a]) if a in c else None
            if cr: notes.update(cr["footnotes"])
            flags[a]= None if cr is None else br["sha256_text"]==cr["sha256_text"]
            records.append({"group":role,"paraId":a,"GEN80":br,"GEN81":cr,"visible_text_same":flags[a]})
# exact source footnotes, original and current by native id
nrows=[]
for id in sorted(notes,key=int):
    def note(d):
        x=d.get(id)
        return {"text":text(x),"sha256_text":h(text(x).encode()),"sha256_xml":h(E.tostring(x,method="c14n",exclusive=True))} if x is not None else None
    nrows.append({"id":id,"GEN80":note(n),"GEN81":note(cn)})
o={"status":"new re-extracted source locks for source-specific attribution intervention","GEN80_SHA256":h(base.read_bytes()),"GEN81_SHA256":h(current.read_bytes()),"count":len(records),"matching_visible":sum(v==True for v in flags.values()),"changed_visible":[a for a,v in flags.items() if v==False],"missing":[a for a,v in flags.items() if v is None],"footnotes_count":len(nrows),"records":records,"footnotes":nrows}
out.write_text(json.dumps(o,ensure_ascii=False,indent=2)+"\n")
print(json.dumps({k:v for k,v in o.items() if k not in ("records","footnotes")},ensure_ascii=False,indent=2))
print(h(out.read_bytes()),out.stat().st_size)
