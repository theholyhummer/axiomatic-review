"""Compare a published layout-only revision against its official predecessor."""
import sys,hashlib,gc
from zipfile import ZipFile
from pathlib import Path
from copy import deepcopy
from lxml import etree as E
from apply_qabli_circular_displays import restore_source_tables_for_replay,chart_parts
from review_running_topic_headers import verify_running_topics,TOPIC_ID,W,PID
from normalize_whole_book_centered import intro_numbering_level
DOC='word/document.xml';STYLES='word/styles.xml';NUMBERING='word/numbering.xml'
ASSET=Path(__file__).resolve().parents[1]/'assets/qabli-circular-displays.zip'
H=('word/headerClassicOdd.xml','word/headerClassicEven.xml');C='{http://schemas.openxmlformats.org/drawingml/2006/chart}'
def c(x):return E.tostring(x,method='c14n')
def digest(x):return hashlib.sha256(x).hexdigest()
def paras(root):return list(root.iter(W+'p'))
def texts(root):return [(p.get(PID),tuple(t.text or '' for t in p.iter(W+'t'))) for p in paras(root)]
def pstyle(r):
    pr=r.find(W+'rPr');st=pr.find(W+'rStyle') if pr is not None else None
    return st.get(W+'val') if st is not None else None
old,new=map(Path,sys.argv[1:3]);
with ZipFile(old) as a,ZipFile(new) as b:
    assert a.testzip() is None and b.testzip() is None
    assert set(a.namelist())==set(b.namelist())
    ra,rb=[E.fromstring(z.read(DOC),E.XMLParser(huge_tree=True)) for z in (a,b)]
    assert len(list(ra.iter(C+'chart')))==len(list(rb.iter(C+'chart')))==2
    tagged=verify_running_topics(b,rb)
    pa,pb=[restore_source_tables_for_replay(r,z,ASSET) for r,z in [(ra,a),(rb,b)]]
    assert pa==pb, 'chart original table/relationship reversal mismatch'
    assert texts(ra)==texts(rb), 'proof paragraph IDs or text slots differed'
    changed_runs=0;intro=0
    for p,q in zip(paras(ra),paras(rb)):
        if p.get(PID)=='5502E895':
            before=p.find(W+'pPr/'+W+'pBdr');after=q.find(W+'pPr/'+W+'pBdr')
            assert before is not None and list(before)[0].tag==W+'top' and after is None
            qpr=q.find(W+'pPr');ppr=p.find(W+'pPr');qpr.insert(ppr.index(before),deepcopy(before));intro+=1
        runs,qs=list(p.iter(W+'r')),list(q.iter(W+'r'))
        assert len(runs)==len(qs)
        for x,y in zip(runs,qs):
            if pstyle(y)==TOPIC_ID and pstyle(x)!=TOPIC_ID:
                assert pstyle(x) in (None,'Heading3Char')
                xr=x.find(W+'rPr');yr=y.find(W+'rPr');assert yr is not None
                # The tagged heading's visible text, existing native direct
                # properties, and proof table geometry must stay exact.
                for prop in xr if xr is not None else []:
                    if prop.tag==W+'rStyle':continue
                    assert any(c(prop)==c(v) for v in yr if v.tag==prop.tag),(p.get(PID),prop.tag)
                y.remove(yr)
                if xr is not None:y.insert(0,deepcopy(xr))
                changed_runs+=1
    assert intro==1 and changed_runs>=tagged and c(ra)==c(rb)
    n0,n1=[E.fromstring(z.read(NUMBERING)) for z in (a,b)]
    l0,l1=intro_numbering_level(ra,n0),intro_numbering_level(rb,n1)
    assert l1.find(W+'suff').get(W+'val')=='space';suff=l1.find(W+'suff');l1.remove(suff)
    if l0.find(W+'suff') is not None:l1.insert(l0.index(l0.find(W+'suff')),deepcopy(l0.find(W+'suff')))
    assert c(n0)==c(n1), 'other numbering XML changed'
    styles0,styles1=[E.fromstring(z.read(STYLES)) for z in (a,b)]
    only=[x for x in styles1.findall(W+'style') if x.get(W+'styleId')==TOPIC_ID];assert len(only)==1;styles1.remove(only[0]);assert c(styles0)==c(styles1)
    allowed={DOC,STYLES,NUMBERING,*H, *(chart_parts(i)[j] for i in (1,2) for j in (0,2))}
    assert all(a.read(n)==b.read(n) for n in set(a.namelist())-allowed)
    print('Proof text and slots, all diagrams data/order and original proof table geometry preserved; numbered heading space, intro rule, running topic fields',tagged,changed_runs,digest(new.read_bytes()))
