"""Exact 40 body and 10 explanatory substitutions and three reviewed geometry operations."""
import sys,gc,ctypes
from zipfile import ZipFile
from hashlib import sha256
from pathlib import Path
from lxml import etree as E
import proof_explanation_appendix as a
from review_round10_overlay import apply_round10
from review_q24_q25_geometry import apply_geometry
from reviewed_qabli6_row12 import verify as verify_row12
W,A=a.W,a.A
C='{http://schemas.openxmlformats.org/drawingml/2006/chart}'
def check(path,rev):
    with ZipFile(path) as z:
        assert z.testzip() is None
        r=E.fromstring(z.read(a.DOCUMENT),E.XMLParser(huge_tree=True))
        verify_row12(r)
        n=a.verify_local(r,strict=rev)
        assert (n['notes'],n['paragraphs'],n['units'])==(169,768,39)
        assert len(list(r.iter(W+'footnoteReference')))==71 and len(list(r.iter(C+'chart')))==2
        assert len(apply_round10(r,'body',reverse=True))==(40 if rev else 0)
        assert len(apply_round10(r,'proof-explanation',reverse=True))==(10 if rev else 0)
        assert apply_geometry(r,reverse=True)==(3 if rev else 0)
        return sha256(a.c14n(r)).hexdigest(),{i:sha256(z.read(i)).hexdigest() for i in z.namelist() if i!=a.DOCUMENT}
x=check(sys.argv[1],False);gc.collect()
try:ctypes.CDLL(None).malloc_trim(0)
except AttributeError:pass
y=check(sys.argv[2],True)
assert x==y
print('exact 40 body, 10 explanatory changes and 3 geometry operations; all other XML and ZIP parts preserved; 71/2/169/768/39',sha256(Path(sys.argv[2]).read_bytes()).hexdigest())
