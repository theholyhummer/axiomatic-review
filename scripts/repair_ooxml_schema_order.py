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
TBLMARORDER='top left bottom right start end'.split()
SETTINGSORDER='writeProtection view zoom removePersonalInformation removeDateAndTime doNotDisplayPageBoundaries displayBackgroundShape printPostScriptOverText printFractionalCharacterWidth printFormsData embedTrueTypeFonts embedSystemFonts saveSubsetFonts saveFormsData mirrorMargins alignBordersAndEdges bordersDoNotSurroundHeader bordersDoNotSurroundFooter gutterAtTop hideSpellingErrors hideGrammaticalErrors activeWritingStyle proofState formsDesign attachedTemplate linkStyles stylePaneFormatFilter stylePaneSortMethod documentType mailMerge revisionView trackRevisions doNotTrackMoves doNotTrackFormatting documentProtection autoFormatOverride styleLockTheme styleLockQFSet defaultTabStop autoHyphenation consecutiveHyphenLimit hyphenationZone doNotHyphenateCaps showEnvelope summaryLength clickAndTypeStyle defaultTableStyle evenAndOddHeaders bookFoldRevPrinting bookFoldPrinting bookFoldPrintingSheets drawingGridHorizontalSpacing drawingGridVerticalSpacing displayHorizontalDrawingGridEvery displayVerticalDrawingGridEvery doNotUseMarginsForDrawingGrid doNotShadeFormData noPunctuationKerning characterSpacingControl printTwoOnOne strictFirstAndLastChars noLineBreaksAfter noLineBreaksBefore savePreviewPicture doNotValidateAgainstSchema saveInvalidXml ignoreMixedContent alwaysShowPlaceholderText doNotDemarcateInvalidXml saveXmlDataOnly useXSLTWhenSaving saveThroughXslt showXMLTags alwaysMergeEmptyNamespace updateFields hdrShapeDefaults footnotePr endnotePr compat docVars rsids mathPr uiCompat97To2003 attachedSchema themeFontLang clrSchemeMapping doNotIncludeSubdocsInStats doNotAutoCompressPictures forceUpgrade captions readModeInkLock schemaLibrary shapeDefaults doNotEmbedSmartTags decimalSymbol listSeparator'.split()
DEDUP_TAGS={W+'pPr',W+'rPr',W+'tblPr',W+'tcPr',W+'trPr',W+'style',W+'pBdr',W+'tblBorders',W+'tcBorders',W+'tblCellMar',W+'tcMar'}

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
    W+'tblCellMar':TBLMARORDER,
    W+'tcMar':TBLMARORDER,
    W+'settings':SETTINGSORDER,
}

def local(tag):
    return E.QName(tag).localname if isinstance(tag,str) else ''

def dedupe(e):
    if e.tag not in DEDUP_TAGS:return 0
    children=list(e);last={}
    for i,c in enumerate(children):last[c.tag]=i
    removed=0
    for i,c in enumerate(children):
        if last[c.tag]!=i:
            e.remove(c);removed+=1
    return removed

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
      'para_count':sum(1 for _ in root.iter(W+'p')),
      'footnote_ref_count':sum(1 for _ in root.iter(W+'footnoteReference')),
      'bookmark_names':[x.get(W+'name') for x in root.iter(W+'bookmarkStart')],
      'bookmark_end_count':sum(1 for _ in root.iter(W+'bookmarkEnd')),
      'math_text':[''.join(t.text or '' for t in x.iter(W+'t')) for x in root.iter(M+'oMath')],
    }

def normalize_para_ids(root):
    ps=[p for p in root.iter(W+'p') if p.get(W14+'paraId')]
    used={int(p.get(W14+'paraId'),16) for p in ps if int(p.get(W14+'paraId'),16)<0x80000000}
    changed=0
    for p in ps:
        old=int(p.get(W14+'paraId'),16)
        if old<0x80000000:continue
        new=old & 0x7fffffff
        while new in used:
            new=(new+1)&0x7fffffff
            if new==0:new=1
        used.add(new);p.set(W14+'paraId',f'{new:08X}');changed+=1
    return changed

def normalize_bookmark_ids(root):
    starts=list(root.iter(W+'bookmarkStart'));ends=list(root.iter(W+'bookmarkEnd'))
    if not starts:return 0
    maxid=max([int(x.get(W+'id')) for x in starts+ends if (x.get(W+'id') or '').lstrip('-').isdigit()] or [0])
    nextid=maxid+1
    seen=set();queues={};changed=0
    for e in root.iter():
        if e.tag==W+'bookmarkStart':
            old=e.get(W+'id')
            if old not in seen:
                new=old;seen.add(old)
            else:
                new=str(nextid);nextid+=1;e.set(W+'id',new);changed+=1
            queues.setdefault(old,[]).append(new)
        elif e.tag==W+'bookmarkEnd':
            old=e.get(W+'id')
            q=queues.get(old,[])
            if q:
                new=q.pop(0)
                if new!=old:e.set(W+'id',new);changed+=1
    return changed

def normalize_values(root,footnote_map):
    changed=0
    if root.tag==W+'styles':
        for rp in root.iter(W+'rPr'):
            for rtl in list(rp.findall(W+'rtl')):
                rp.remove(rtl);changed+=1
        for pp in root.iter(W+'pPr'):
            for rp in list(pp.findall(W+'rPr')):
                pp.remove(rp);changed+=1
    for e in list(root.iter(W+'bidiVisual')):
        k=W+'val';v=e.get(k)
        if v in ('1','true','on'):
            if k in e.attrib:e.attrib.pop(k);changed+=1
        elif v in ('0','false','off'):
            parent=e.getparent()
            if parent is not None:parent.remove(e);changed+=1
    for tag in (W+'footnoteReference',W+'footnote'):
        for e in root.iter(tag):
            k=W+'id';v=e.get(k)
            if v in footnote_map:
                e.set(k,footnote_map[v]);changed+=1
    return changed

def patch_xml(raw,footnote_map):
    parser=E.XMLParser(remove_blank_text=False,huge_tree=True,resolve_entities=False)
    root=E.fromstring(raw,parser);before=signature(root)
    reordered=0;deduped=0
    for e in list(root.iter()):
        deduped+=dedupe(e)
        order=ORDERS.get(e.tag)
        if order and reorder(e,order):reordered+=1
    normalized=normalize_values(root,footnote_map)
    normalized+=normalize_para_ids(root)
    normalized+=normalize_bookmark_ids(root)
    removed=filter_ignorable(root)
    assert before==signature(root),'semantic signature changed'
    return E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True),reordered,removed,normalized,deduped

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
    changed=[];reordered=removed=normalized=deduped=0
    with ZipFile(src) as zin:
        fmap=footnote_mapping(zin)
        with ZipFile(dst,'w') as zout:
            zout.comment=zin.comment
            for info in zin.infolist():
                data=zin.read(info.filename);out=data
                if info.filename.endswith('.xml') and (info.filename.startswith('word/') or info.filename=='[Content_Types].xml'):
                    try:
                        out,n,r,v,d=patch_xml(data,fmap);reordered+=n;removed+=r;normalized+=v;deduped+=d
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
    result={'status':'repaired','changed_parts':changed,'reordered_property_containers':reordered,'removed_undefined_ignorable_prefixes':removed,'normalized_schema_values':normalized,'deduplicated_property_children':deduped,'footnote_id_map':fmap,'sha256':hashlib.sha256(dst.read_bytes()).hexdigest()}
    if report:report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(result,ensure_ascii=False))
    return result

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('input',type=Path);ap.add_argument('output',type=Path);ap.add_argument('--report',type=Path)
    a=ap.parse_args();patch(a.input,a.output,a.report)
