"""One native two-line RTL drop cap, reversible without changing the authored text.

The initial alif is non-joining on its left. Word represents a true drop cap as
a one-character framed paragraph followed by the remainder of the paragraph.
Only this exact paragraph is permitted to be framed and enlarged.
"""
from copy import copy, deepcopy
from pathlib import Path
from zipfile import ZipFile
import json
from lxml import etree as E

W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
PID='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
DOC='word/document.xml'
INTRO='220B465D'
CAP='76DF0150'
TITLE='5502E895'
PLAN=Path(__file__).resolve().parents[1]/'review/parenthetical-editorial-review.json'

def text(p):
    return ''.join(n.text or '' for n in p.iter(W+'t'))

def expected():
    return json.loads(PLAN.read_text(encoding='utf-8'))['changed'][INTRO]['new']

def locate(root):
    ps=[p for p in root.iter(W+'p') if p.get(PID)==INTRO]
    assert len(ps)==1
    p=ps[0]
    assert p.getparent() is root.find(W+'body')
    caps=[p for p in root.iter(W+'p') if p.get(PID)==CAP]
    assert len(caps)<=1
    return p,caps[0] if caps else None

def first_run(p):
    r=p.find(W+'r')
    assert r is not None and r.find(W+'rPr') is not None
    ts=list(r.iter(W+'t'))
    assert len(ts)==1
    assert [x for x in r if x.tag not in {W+'rPr',W+'t'}]==[]
    return r,ts[0]

def build_cap(p):
    r,t=first_run(p)
    assert t.text and t.text.startswith('المذاهب') and text(p)==expected()
    assert all(not n.text for n in list(p.iter(W+'t'))[1:])
    assert [x.get(W+'id') for x in p.iter(W+'footnoteReference')]==['1']
    pp=deepcopy(p.find(W+'pPr'))
    assert pp.find(W+'framePr') is None and pp.find(W+'bidi').get(W+'val')=='1'
    assert pp.find(W+'jc').get(W+'val')=='center'
    frame=E.Element(W+'framePr',{W+'dropCap':'drop',W+'lines':'2',W+'wrap':'around',
                                  W+'hAnchor':'text',W+'vAnchor':'text',
                                  W+'xAlign':'right',W+'hSpace':'90'})
    pp.insert(0,frame)
    sp=pp.find(W+'spacing');sp.set(W+'line','280');sp.set(W+'lineRule','exact')
    initial=deepcopy(r);initial.find(W+'t').text='ا'
    pr=initial.find(W+'rPr')
    for k,v in [('sz','70'),('szCs','70'),('bCs','1'),('b','1'),('spacing','0')]:
        assert pr.find(W+k) is not None
        pr.find(W+k).set(W+'val',v)
    cap=E.Element(W+'p',{PID:CAP})
    cap.append(pp);cap.append(initial)
    return cap

def normalized(x):
    # Namespace prefixes change upon insertion into the main part. Compare
    # every expanded element/attribute name, text and child in order.
    return (x.tag,tuple(sorted(x.attrib.items())),x.text or '',tuple((normalized(c),c.tail or '') for c in x))

def verify(root):
    p,cap=locate(root)
    if cap is None:
        return 0
    assert p.getprevious() is cap and cap.getprevious().get(PID)==TITLE
    assert text(cap)=='ا' and text(p)=='لمذاهب'+expected()[len('المذاهب'):]
    assert not list(cap.iter(W+'footnoteReference'))
    before=deepcopy(p);r,t=first_run(before);t.text='ا'+t.text
    assert normalized(cap)==normalized(build_cap(before)), 'unexpected intro drop cap geometry'
    return 1

def apply(root, *, reverse=False):
    p,cap=locate(root)
    if cap is not None:
        assert verify(root)==1
        if not reverse:return 0
        r,t=first_run(p);t.text='ا'+t.text
        p.getparent().remove(cap)
        assert text(p)==expected()
        return 1
    if reverse:return 0
    assert p.getprevious().get(PID)==TITLE
    cap=build_cap(p)
    r,t=first_run(p);t.text=t.text[1:]
    p.addprevious(cap)
    assert verify(root)==1
    return 1

def restore_for_prose_file(path):
    """Temporary editorial input: put the initial back before paragraph ledgers."""
    path=Path(path)
    with ZipFile(path) as src:
        xml=src.read(DOC)
        if CAP.encode() not in xml:return 0
        root=E.fromstring(xml,E.XMLParser(huge_tree=True))
        if not apply(root,reverse=True):return 0
        tmp=path.with_suffix('.drop-cap-replay.tmp')
        with ZipFile(tmp,'w') as out:
            out.comment=src.comment
            for item in src.infolist():
                out.writestr(copy(item),E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True) if item.filename==DOC else src.read(item))
    tmp.replace(path)
    return 1
