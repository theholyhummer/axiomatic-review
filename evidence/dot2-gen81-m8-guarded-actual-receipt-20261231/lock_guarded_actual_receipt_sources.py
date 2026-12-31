import hashlib,json,zipfile
from lxml import etree as E
from pathlib import Path
B=Path("recovery/GEN80/restore")
P=B/"D2-current/01-D2-CURRENT-GEN81.docx"
BASE=B/"D1-GEN80-basis/01-CANONICAL-CURRENT-GEN80.docx"
N={'w':'http://schemas.openxmlformats.org/wordprocessingml/2006/main','w14':'http://schemas.microsoft.com/office/word/2010/wordml'}
def sha(b): return hashlib.sha256(b).hexdigest()
def hx(t): return sha(t.encode('utf-8'))
def load(path):
    z=zipfile.ZipFile(path); assert z.testzip() is None
    r=E.fromstring(z.read("word/document.xml"))
    f=E.fromstring(z.read("word/footnotes.xml"))
    ps=r.xpath("//w:p",namespaces=N)
    pid=lambda x:x.get('{'+N['w14']+'}paraId')
    ids={pid(p):i for i,p in enumerate(ps) if pid(p)}
    return (ps,ids,f)
def txt(p): return ''.join(p.xpath(".//w:t/text()",namespaces=N))
def cx(p): return sha(E.tostring(p,method="c14n",exclusive=True,with_comments=False))
def idof(p): return p.get('{'+N['w14']+'}paraId')
def locks(data,id):
    ps,idx,f=data
    i=idx[id]; p=ps[i]
    c=[{'id':idof(q),'text_sha256':hx(txt(q))} for q in ps[max(0,i-2):i+3]]
    notes=p.xpath(".//w:footnoteReference/@w:id",namespaces=N)
    result={'position':i,'text_sha256':hx(txt(p)),'xml_sha256':cx(p),'context_sha256':hx(json.dumps(c,ensure_ascii=False,separators=(',',':'))),'context_entries':c,'footnote_ids':notes}
    return result
ids="""77A20002 D1B40009 6FC91006 6C0E0203 6C0E0205 76D00A10 76D00A11 76D00A12 76D00A13 7001088A 1D3B2888 018EB59D 5AD9F118 7603143C 6F2C4A63 3F6D41FF 00E808DE 490A048A 2BF8DD16 76483EE4 6EA4992B 58890976 56CAE37A 1155DA81 6FC8B006 4775FAF3 6927A812 7276E813 0776BF8C 70536712 714BD793 0428D1C1 2D038386 04CA5DAB 62780A03 09C4EC4B 3C013542 76E3000C 76E3000D 76E3000E 76E3001C 76E30027 76E30048 76E3004C 76E30051 76E30053 76E30054 76E30055 76E30056 76E30057 76E30058 D1A4001C D1A4001D D1A4001E D1A40020 D1A4001F 0F15FF4D 6206D302 0354A4B9 613FF67E 49BF1F26 5439D8D1 0A687A9D 239350DD 4C644FEE 74508D1A 0B4C26E2 55320506 7AF79643 1B420F26 504BE6E4 0AE59A9D 2BC8E66F 553D066A 540532B2 2A3AF1C2 325967A2 77111325 65186C93 750A203C 7150000D 7150000E 50C3A331 7C5872FA 683FDB67 74D0DE8C 0BF6A2CA 0FCFD1AA 32AB15AA 686AE95B 688736A7 46BF8C2C 2BB2878C 5918A77D 118BACA2 28BF209C 7CA6D1D7 63CB8F66 6FC8D003 6FC8D005 6FC8D006 6FC8D007 6FC8D008 467A0CF7 59BBE667 6AEA5F0E""".split()
d=load(P); b=load(BASE)
m8start=d[1]['7CA6D1D7']; m8end=d[1]['6AEA5F0E']
assert m8start<m8end
scopes=[('D1A4000D','D1A40018'),('77A20002','D2A00301'),('76E30009','76E3003A'),('0B54A2C2','24653D3D'),('5AEB0CC6','354DDC98'),('07148977','66CF0D12'),('3695C83B','29E4F7DC'),('17E1B790','77B1F6C2'),('77F6F7C8','076A8CC3'),('76E30009','76E3002A'),('76E3004D','D1A4001F'),('5DBBF795','4C644FEE'),('79213DC8','750A203C'),('366A79A0','46BF8C2C'),('7CA6D1D7','6AEA5F0E')]
for lo,hi in scopes:
    assert d[1][lo]<=d[1][hi]
    ids.extend(idof(p) for p in d[0][d[1][lo]:d[1][hi]+1] if idof(p))
ids.extend(['07031579','D1B40009','6FC91006','76D00A14','77A20004','77A20005','D2A00300','D2A00301','76E30010','76E3003A'])
ids=list(dict.fromkeys(ids))
rows={}
noteids=set()
for id in ids:
    l=locks(d,id)
    l['base']=locks(b,id) if id in b[1] else None
    noteids.update(l['footnote_ids'])
    rows[id]=l
notes={}
for ni in sorted(noteids,key=int):
    notes[ni]={}
    for label, data in [('gen81',d),('gen80',b)]:
        q=data[2].xpath(f"w:footnote[@w:id='{ni}']",namespaces=N)
        if q: notes[ni][label]={'text_sha256':hx(txt(q[0])),'xml_sha256':cx(q[0])}
output={'gen81_sha256':sha(P.read_bytes()),'gen80_sha256':sha(BASE.read_bytes()),'agents_sha256':sha((B/'AGENTS-main.md').read_bytes()),'shift_handoff_sha256':sha((B/'SHIFT_HANDOFF-main.md').read_bytes()),'source_anchors':len(rows),'footnotes':notes,'same_text_xml':sum(bool(x['base']) and x['text_sha256']==x['base']['text_sha256'] and x['xml_sha256']==x['base']['xml_sha256'] for x in rows.values()),'same_context':sum(bool(x['base']) and x['context_sha256']==x['base']['context_sha256'] for x in rows.values()),'rows':rows}
print(json.dumps(output,ensure_ascii=False,sort_keys=True,separators=(',',':')))
