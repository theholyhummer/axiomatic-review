"""Exact 55 body and 23 proof-explanation substitutions; no other XML or package changes."""
import sys,gc,ctypes,json
from zipfile import ZipFile
from hashlib import sha256
from pathlib import Path
from lxml import etree as E
import proof_explanation_appendix as a
from review_round8_overlay import native_pair,SOURCE
from reviewed_qabli6_row12 import verify as verify_row12
from review_q20_page_flow import apply_q20_page_flow
from review_philosopher_differentiation import apply_comparison
W,A=a.W,a.A
C='{http://schemas.openxmlformats.org/drawingml/2006/chart}'
rows=json.loads(SOURCE.read_text(encoding='utf-8'))['changed']
def pack(path,new):
    with ZipFile(path) as z:
        assert z.testzip() is None
        x=E.fromstring(z.read(a.DOCUMENT),E.XMLParser(huge_tree=True))
        assert apply_comparison(x,reverse=True)==int(new)
        assert apply_q20_page_flow(x,reverse=True)==3*int(new)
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
        assert seen==set(rows) and len(seen)==78
        assert len(list(x.iter(W+'footnoteReference')))==71 and len(list(x.iter(C+'chart')))==2
        return texts,sha256(a.c14n(x)).hexdigest(),{n:sha256(z.read(n)).hexdigest() for n in z.namelist() if n!=a.DOCUMENT},set(z.namelist())
old,so,go,no=pack(sys.argv[1],False);gc.collect()
try:ctypes.CDLL(None).malloc_trim(0)
except AttributeError:pass
new,sn,gn,nn=pack(sys.argv[2],True)
assert old.keys()==new.keys() and so==sn and go==gn and no==nn
assert {k for k in old if old[k]!=new[k]}==set(rows)
assert new['500F1FBE'].startswith('٣٣ ') and new['6F41AD3D'].startswith('٣٤ ')
assert old['42ED8F56']==new['42ED8F56'] and old['725CE07D']==new['725CE07D'] and old['28E4A893']==new['28E4A893']
print('exact 55 body and 23 explanatory changes plus Leibniz/Descartes introductory comparison and three Q20 page-flow/root-rail corrections, all other XML and package parts preserved; 71 footnotes, two charts, 169/768/39',sha256(Path(sys.argv[2]).read_bytes()).hexdigest())
