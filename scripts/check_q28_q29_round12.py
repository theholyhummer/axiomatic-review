"""Exact 41 body and 10 proof-explanation substitutions; no other XML or package changes."""
import sys,gc,ctypes,json
from zipfile import ZipFile
from hashlib import sha256
from pathlib import Path
from lxml import etree as E
import proof_explanation_appendix as a
from review_round12_overlay import native_pair,SOURCE
from reviewed_qabli6_row12 import verify as verify_row12
W,A=a.W,a.A
C='{http://schemas.openxmlformats.org/drawingml/2006/chart}'
rows=json.loads(SOURCE.read_text(encoding='utf-8'))['changed']
def pack(path,new):
    with ZipFile(path) as z:
        assert z.testzip() is None
        x=E.fromstring(z.read(a.DOCUMENT),E.XMLParser(huge_tree=True))
        verify_row12(x)
        note=a.verify_local(x,strict=new)
        assert (note['notes'],note['paragraphs'],note['units'])==(169,768,39)
        seen=set();texts={}
        for p in x.iter(W+'p'):
            k=p.get(A)
            if not k:continue
            nodes=list(p.iter(W+'t'));actual=[n.text or '' for n in nodes];texts[k]=''.join(actual)
            if k not in rows:continue
            assert k not in seen;seen.add(k)
            assert actual==native_pair(rows[k])[int(new)],(k,actual)
            for n in nodes:
                if n.text:n.text=None
        assert seen==set(rows) and len(seen)==51
        assert len(list(x.iter(W+'footnoteReference')))==71 and len(list(x.iter(C+'chart')))==2
        return texts,sha256(a.c14n(x)).hexdigest(),{n:sha256(z.read(n)).hexdigest() for n in z.namelist() if n!=a.DOCUMENT},set(z.namelist())
old,so,go,no=pack(sys.argv[1],False);gc.collect()
try:ctypes.CDLL(None).malloc_trim(0)
except AttributeError:pass
new,sn,gn,nn=pack(sys.argv[2],True)
assert old.keys()==new.keys() and so==sn and go==gn and no==nn
assert {k for k in old if old[k]!=new[k]}==set(rows)
assert old['40173436']==new['40173436'] and old['385C0463']==new['385C0463']
print('exact 41 body and 10 explanatory changes, all other XML and package parts preserved; 71 footnotes, two charts, 169/768/39',sha256(Path(sys.argv[2]).read_bytes()).hexdigest())
