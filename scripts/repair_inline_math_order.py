#!/usr/bin/env python3
"""Restore and lock the inline OMML order in the preliminary Q2 explanatory paragraph."""
from __future__ import annotations
import argparse, hashlib, json, re
from copy import copy, deepcopy
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E

W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
XML='{http://www.w3.org/XML/1998/namespace}'
DOC='word/document.xml'
PID='28B10002'
LEFT='¬¬∃x P(x)'
RIGHT='∃x P(x)'

def wtext(x):
    return ''.join(t.text or '' for t in x.iter(W+'t'))

def mtext(x):
    return ''.join(t.text or '' for t in x.iter(M+'t'))

def norm(s):
    return re.sub(r'\s+','',s)

def by_pid(root):
    found=[p for p in root.iter(W+'p') if p.get(W14+'paraId')==PID]
    assert len(found)==1,(PID,len(found))
    return found[0]

def top_child(p,node):
    x=node
    while x.getparent() is not p:
        x=x.getparent()
        assert x is not None,(PID,'math outside paragraph')
    return x

def direct_math_nodes(p):
    maths=list(p.iter(M+'oMath'))
    assert len(maths)==2,(PID,'expected two inline math objects',len(maths))
    wanted={norm(LEFT):None,norm(RIGHT):None}
    for x in maths:
        k=norm(mtext(x))
        assert k in wanted,(PID,'unexpected formula',mtext(x))
        assert wanted[k] is None,(PID,'duplicate formula',mtext(x))
        wanted[k]=top_child(p,x)
    assert wanted[norm(LEFT)] is not wanted[norm(RIGHT)]
    return wanted[norm(LEFT)],wanted[norm(RIGHT)]

def linear(p):
    out=[]
    for ch in p:
        if ch.tag==W+'pPr':
            continue
        if ch.tag==W+'r':
            out.append(wtext(ch))
            continue
        if ch.tag==M+'oMath':
            out.append('⟦'+norm(mtext(ch))+'⟧')
            continue
        # Inline OMML may be wrapped; preserve it as one token.
        mm=list(ch.iter(M+'oMath'))
        if mm:
            assert len(mm)==1,(PID,'compound math wrapper')
            out.append('⟦'+norm(mtext(mm[0]))+'⟧')
            continue
        if ch.tag in (W+'bookmarkStart',W+'bookmarkEnd'):
            continue
        if wtext(ch):
            out.append(wtext(ch))
    return ''.join(out)

def check(root):
    p=by_pid(root)
    left,right=direct_math_nodes(p)
    s=re.sub(r'\s+',' ',linear(p)).strip()
    token='من ⟦'+norm(LEFT)+'⟧ إلى ⟦'+norm(RIGHT)+'⟧'
    assert token in s,(PID,'inline math order not restored',s)
    assert not s.endswith('⟦'+norm(RIGHT)+'⟧'),(PID,'formula stranded at paragraph end')
    return {
        'status':'verified',
        'para_id':PID,
        'left_formula':LEFT,
        'right_formula':RIGHT,
        'inline_sequence':token,
        'math_objects':2,
    }

def clone_text_run(template,text):
    r=deepcopy(template)
    for ch in list(r):
        if ch.tag!=W+'rPr':
            r.remove(ch)
    t=E.SubElement(r,W+'t')
    if text[:1].isspace() or text[-1:].isspace():
        t.set(XML+'space','preserve')
    t.text=text
    return r

def repair(root):
    p=by_pid(root)
    try:
        report=check(root)
        report['changed']=False
        return report
    except AssertionError:
        pass
    left,right=direct_math_nodes(p)
    # This is an explanatory paragraph: no fields, links, notes or bookmarks may
    # be discarded while reconstructing its inline text/math sequence.
    assert not list(p.iter(W+'fldChar')),(PID,'field in target')
    assert not list(p.iter(W+'hyperlink')),(PID,'hyperlink in target')
    assert not list(p.iter(W+'footnoteReference')),(PID,'footnote in target')
    assert not list(p.iter(W+'bookmarkStart')) and not list(p.iter(W+'bookmarkEnd')),(PID,'bookmark in target')
    runs=[ch for ch in p if ch.tag==W+'r']
    assert runs,(PID,'no text run')
    for r in runs:
        assert all(ch.tag in (W+'rPr',W+'t') for ch in r),(PID,'non-text run payload')
    plain=''.join(wtext(r) for r in runs)
    m=re.search(r'من\s+إلى',plain)
    assert m,(PID,'collapsed inline marker missing',plain[:500])
    prefix=plain[:m.start()]+'من '
    suffix=plain[m.end():]
    template=next(r for r in runs if wtext(r))
    keep=[ch for ch in p if ch.tag==W+'pPr']
    assert len(keep)<=1
    for ch in list(p):
        if ch.tag!=W+'pPr':
            p.remove(ch)
    p.append(clone_text_run(template,prefix))
    p.append(left)
    p.append(clone_text_run(template,' إلى '))
    p.append(right)
    if suffix:
        p.append(clone_text_run(template,suffix))
    report=check(root)
    report['changed']=True
    return report

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('docx',type=Path)
    ap.add_argument('--check',action='store_true')
    ap.add_argument('--report',type=Path,required=True)
    a=ap.parse_args()
    tmp=a.docx.with_suffix('.inline-math.tmp')
    with ZipFile(a.docx) as zin:
        root=E.fromstring(zin.read(DOC),E.XMLParser(remove_blank_text=False,huge_tree=True))
        before=[E.tostring(x) for x in root.iter(M+'oMath')]
        report=check(root) if a.check else repair(root)
        after=[E.tostring(x) for x in root.iter(M+'oMath')]
        assert before==after,(PID,'math objects changed')
        if not a.check:
            xml=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
            with ZipFile(tmp,'w') as zout:
                zout.comment=zin.comment
                for info in zin.infolist():
                    zout.writestr(copy(info),xml if info.filename==DOC else zin.read(info.filename))
            with ZipFile(tmp) as zout:
                assert zout.testzip() is None
                assert zin.namelist()==zout.namelist()
                assert all(zin.read(n)==zout.read(n) for n in zin.namelist() if n!=DOC)
    if not a.check:
        tmp.replace(a.docx)
    report['sha256']=hashlib.sha256(a.docx.read_bytes()).hexdigest()
    a.report.parent.mkdir(parents=True,exist_ok=True)
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(report,ensure_ascii=False))

if __name__=='__main__':
    main()
