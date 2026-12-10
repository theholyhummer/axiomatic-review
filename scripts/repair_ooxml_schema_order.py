#!/usr/bin/env python3
from __future__ import annotations
import argparse, json, hashlib
from copy import copy
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E

W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
MC='{http://schemas.openxmlformats.org/markup-compatibility/2006}'

PORDER='pStyle keepNext keepLines pageBreakBefore framePr widowControl numPr suppressLineNumbers pBdr shd tabs suppressAutoHyphens kinsoku wordWrap overflowPunct topLinePunct autoSpaceDE autoSpaceDN bidi adjustRightInd snapToGrid spacing ind contextualSpacing mirrorIndents suppressOverlap jc textDirection textAlignment textboxTightWrap outlineLvl divId cnfStyle rPr sectPr pPrChange'.split()
RORDER='rStyle rFonts b bCs i iCs caps smallCaps strike dstrike outline shadow emboss imprint noProof snapToGrid vanish webHidden color spacing w kern position sz szCs highlight u effect bdr shd fitText vertAlign rtl cs em lang eastAsianLayout specVanish oMath rPrChange'.split()
SORDER='headerReference footerReference footnotePr endnotePr type pgSz pgMar paperSrc pgBorders lnNumType pgNumType cols formProt vAlign noEndnote titlePg textDirection bidi rtlGutter docGrid printerSettings sectPrChange'.split()
TORDER='tblStyle tblpPr tblOverlap bidiVisual tblStyleRowBandSize tblStyleColBandSize tblW jc tblCellSpacing tblInd tblBorders shd tblLayout tblCellMar tblLook tblCaption tblDescription tblPrChange'.split()
CORDER='cnfStyle tcW gridSpan hMerge vMerge tcBorders shd noWrap tcMar textDirection tcFitText vAlign hideMark headers cellIns cellDel cellMerge tcPrChange'.split()
TRORDER='cnfStyle divId gridBefore gridAfter wBefore wAfter cantSplit trHeight tblHeader tblCellSpacing jc hidden ins del trPrChange'.split()
STYLEORDER='name aliases basedOn next link autoRedefine hidden uiPriority semiHidden unhideWhenUsed qFormat locked personal personalCompose personalReply rsid pPr rPr tblPr trPr tcPr tblStylePr'.split()
PBDRORDER='top left bottom right between bar'.split()
TBDRORDER='top left bottom right insideH insideV tl2br tr2bl'.split()

ORDERS={
    W+'pPr':PORDER,
    W+'rPr':RORDER,
    W+'sectPr':SORDER,
    W+'tblPr':TORDER,
    W+'tcPr':CORDER,
    W+'trPr':TRORDER,
    W+'style':STYLEORDER,
    W+'pBdr':PBDRORDER,
    W+'tblBorders':TBDRORDER,
    W+'tcBorders':TBDRORDER,
}

def local(tag):
    return E.QName(tag).localname if isinstance(tag,str) else ''

def reorder(e, order):
    rank={name:i for i,name in enumerate(order)}
    children=list(e)
    decorated=[(rank.get(local(c.tag),len(rank)),i,c) for i,c in enumerate(children)]
    new=[c for _,_,c in sorted(decorated,key=lambda x:(x[0],x[1]))]
    if new==children:return False
    for c in children:e.remove(c)
    for c in new:e.append(c)
    return True

def filter_ignorable(root):
    key=MC+'Ignorable';value=root.get(key)
    if not value:return 0
    defined={p for p in root.nsmap if p}
    old=value.split();new=[p for p in old if p in defined]
    if new==old:return 0
    if new:root.set(key,' '.join(new))
    else:root.attrib.pop(key,None)
    return len(old)-len(new)

def signature(root):
    return {
      'text':[x.text or '' for x in root.iter(W+'t')],
      'instr':[x.text or '' for x in root.iter(W+'instrText')],
      'para_ids':[x.get(W14+'paraId') for x in root.iter(W+'p') if x.get(W14+'paraId')],
      'footnote_ref_count':sum(1 for _ in root.iter(W+'footnoteReference')),
      'bookmarks_start':[(x.get(W+'id'),x.get(W+'name')) for x in root.iter(W+'bookmarkStart')],
      'bookmarks_end':[x.get(W+'id') for x in root.iter(W+'bookmarkEnd')],
      'math_text':[''.join(t.text or '' for t in x.iter(W+'t')) for x in root.iter(M+'oMath')],
    }

def normalize_values(root,footnote_map):
    changed=0
    for e in root.iter(W+'bidiVisual'):
        k=W+'val';v=e.get(k)
        if v in ('1','true','on'):
            if k in e.attrib:e.attrib.pop(k);changed+=1
        elif v in ('0','false','off') and v!='false':
            e.set(k,'false');changed+=1
    for tag in (W+'footnoteReference',W+'footnote'):
        for e in root.iter(tag):
            k=W+'id';v=e.get(k)
            if v in footnote_map:
                e.set(k,footnote_map[v]);changed+=1
    return changed

def patch_xml(raw,footnote_map):
    parser=E.XMLParser(remove_blank_text=False,huge_tree=True,resolve_entities=False)
    root=E.fromstring(raw,parser);before=signature(root)
    reordered=0
    for e in root.iter():
        order=ORDERS.get(e.tag)
        if order and reorder(e,order):reordered+=1
    normalized=normalize_values(root,footnote_map)
    removed=filter_ignorable(root)
    assert before==signature(root),'semantic signature changed'
    return E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True),reordered,removed,normalized

def footnote_mapping(zin):
    if 'word/footnotes.xml' not in zin.namelist():return {}
    root=E.fromstring(zin.read('word/footnotes.xml'))
    ids=[int(x.get(W+'id')) for x in root.findall(W+'footnote') if int(x.get(W+'id'))>0]
    used={x for x in ids if x<=32767};bad=sorted({x for x in ids if x>32767})
    mapping={};candidate=32000
    for old in bad:
        while candidate in used or candidate>32767:candidate+=1
        if candidate>32767:raise ValueError('no legal footnote IDs available')
        mapping[str(old)]=str(candidate);used.add(candidate);candidate+=1
    return mapping

def patch(src:Path,dst:Path,report:Path|None=None):
    changed=[];reordered=removed=normalized=0
    with ZipFile(src) as zin:
        fmap=footnote_mapping(zin)
        with ZipFile(dst,'w') as zout:
            zout.comment=zin.comment
            for info in zin.infolist():
                data=zin.read(info.filename);out=data
                if info.filename.endswith('.xml') and (info.filename.startswith('word/') or info.filename=='[Content_Types].xml'):
                    try:
                        out,n,r,v=patch_xml(data,fmap);reordered+=n;removed+=r;normalized+=v
                    except E.XMLSyntaxError:out=data
                if out!=data:changed.append(info.filename)
                zout.writestr(copy(info),out)
    with ZipFile(dst) as z:
        assert z.testzip() is None
        if 'word/footnotes.xml' in z.namelist():
            fn=E.fromstring(z.read('word/footnotes.xml'))
            ids={int(x.get(W+'id')) for x in fn.findall(W+'footnote') if int(x.get(W+'id'))>0}
            assert all(x<=32767 for x in ids),max(ids)
            refs=[]
            for name in z.namelist():
                if name.startswith('word/') and name.endswith('.xml'):
                    root=E.fromstring(z.read(name))
                    refs += [int(x.get(W+'id')) for x in root.iter(W+'footnoteReference')]
            assert all(x<=32767 for x in refs),max(refs,default=0)
            assert set(refs)<=ids,(sorted(set(refs)-ids)[:20])
    result={'status':'repaired','changed_parts':changed,'reordered_property_containers':reordered,'removed_undefined_ignorable_prefixes':removed,'normalized_schema_values':normalized,'footnote_id_map':fmap,'sha256':hashlib.sha256(dst.read_bytes()).hexdigest()}
    if report:report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(result,ensure_ascii=False))
    return result

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('input',type=Path);ap.add_argument('output',type=Path);ap.add_argument('--report',type=Path)
    a=ap.parse_args();patch(a.input,a.output,a.report)
