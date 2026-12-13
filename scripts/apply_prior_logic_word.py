#!/usr/bin/env python3
"""Insert the checked prior-logic manuscript before PriorMinusOne.
All four proof tables are native RTL Word tables; preserve all previous XML."""
from pathlib import Path
from copy import copy
from zipfile import ZipFile
import re,sys,json
from xml.etree import ElementTree as ET
from apply_arabic_layout import tx
from apply_verified_edits import source_paragraphs
from polish_preliminary_prose import equivalent
from remove_ai_prose_patterns import FULL,TEXT_SUBS,TRANSITIONS,internal_status_cleanup,direct_style_cleanup
ROOT=Path(__file__).resolve().parents[1]
MANUSCRIPT=ROOT/'review/prior-logic-manuscript.md'
DOC='word/document.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
ANCHOR='18849105'
START='76E10000'
def text(p): return ''.join(x.text or '' for x in p.iter(W+'t'))
def clean(s):return s.replace('**','').strip()
LEGACY_NUMBERING=json.loads((ROOT/'review/book-renumbering-legacy-map.json').read_text(encoding='utf-8'))
LEGACY_PRELIMINARY=LEGACY_NUMBERING['series']['preliminary']

def canonical_legacy_preliminary(value):
    digits=str.maketrans('0123456789','٠١٢٣٤٥٦٧٨٩')
    for old,new in LEGACY_PRELIMINARY.items():
        if not old.startswith('-'):
            continue
        n=str(abs(int(old)))
        ar_n=n.translate(digits)
        replacement=str(new).translate(digits)
        for token in (f'قبلي ناقص {n}',f'قبلي ناقص {ar_n}',f'قبلي {old}'):
            value=value.replace(token,f'قبلي {replacement}')
    return value

def cleanup_projection(value):
    new=direct_style_cleanup(internal_status_cleanup(value))
    if new!=value:
        return new
    if re.match(r'^\\s*(?:[٠-٩0-9]+|[متق]\\s*[٠-٩0-9]+|اعتراض\\b|الجواب\\b|بالخلف\\b|لنفرض\\b)',value):
        return value
    for rg,repl in TEXT_SUBS+TRANSITIONS:
        new=rg.sub(repl,new)
    return new

def deployed_variants(expected,pid=None):
    sources=[expected,canonical_legacy_preliminary(expected)]
    if pid in FULL:
        sources.extend([FULL[pid],canonical_legacy_preliminary(FULL[pid])])
    variants=[]
    for source in sources:
        for candidate in (source,cleanup_projection(source)):
            if candidate not in variants:
                variants.append(candidate)
    return variants

def deployed_equivalent(actual,expected,pid=None):
    return any(equivalent(actual,v) for v in deployed_variants(expected,pid))

def render():
    n=0; expected={}; blocks=[]; tables=[]; splits={}
    def para(t,level=0,cell=False,bold=False,pid_override=None):
        nonlocal n
        if pid_override is None:
            pid=f'{0x76E10000+n:08X}';n+=1
        else:pid=pid_override
        t=clean(t);expected[pid]=t
        style='Heading3' if level==1 else 'Normal'
        keep='<w:keepNext/><w:keepLines/>' if level else ''
        alignment='center'
        pr=f'<w:pStyle w:val="{style}"/>{keep}<w:bidi/><w:snapToGrid w:val="0"/><w:spacing w:before="{100 if level else 0}" w:after="{50 if cell else 80}" w:line="{260 if cell else 280}" w:lineRule="auto"/><w:jc w:val="{alignment}"/>'
        if level!=1:pr+='<w:outlineLvl w:val="9"/>'
        return f'<w:p w14:paraId="{pid}" w14:textId="77777777"><w:pPr>{pr}</w:pPr>'+tx(t,14 if cell else (18 if level==1 else 16),bold or level==1)+'</w:p>'
    def table(rows):
        count=len(rows[0]);assert all(len(r)==count for r in rows)
        widths={4:[1900,3100,3100,1900],5:[1450,2200,2250,2250,1850]}[count]
        assert sum(widths)==10000
        s='<w:tbl><w:tblPr><w:bidiVisual/><w:tblW w:w="10000" w:type="dxa"/><w:jc w:val="center"/><w:tblBorders>'+''.join(f'<w:{k} w:val="single" w:sz="4" w:color="000000"/>' for k in ['top','bottom','insideH'])+'</w:tblBorders><w:tblLayout w:type="fixed"/><w:tblCellMar><w:top w:w="70" w:type="dxa"/><w:left w:w="75" w:type="dxa"/><w:bottom w:w="70" w:type="dxa"/><w:right w:w="75" w:type="dxa"/></w:tblCellMar></w:tblPr><w:tblGrid>'+''.join(f'<w:gridCol w:w="{width}"/>' for width in widths)+'</w:tblGrid>'
        for i,row in enumerate(rows):
            s+='<w:tr><w:trPr><w:cantSplit/>'+('<w:tblHeader/>' if i==0 else '')+'</w:trPr>'
            for width,t in zip(widths,row):
                s+=f'<w:tc><w:tcPr><w:tcW w:w="{width}" w:type="dxa"/>'+''+'<w:vAlign w:val="center"/></w:tcPr>'+para(t,cell=True,bold=i==0)+'</w:tc>'
            s+='</w:tr>'
        tables.append([[clean(t) for t in row] for row in rows])
        return s+'</w:tbl>'
    lines=MANUSCRIPT.read_text(encoding='utf-8').splitlines()
    i=0
    while i<len(lines):
        line=lines[i].strip()
        if not line:i+=1;continue
        if line.startswith('|'):
            rows=[]
            while i<len(lines) and lines[i].strip().startswith('|'):
                row=[s.strip() for s in lines[i].strip().strip('|').split('|')]
                if not all(re.fullmatch(r'[: -]+',s) for s in row):rows.append(row)
                i+=1
            blocks.append(table(rows));continue
        if line.startswith('#'):
            marks,_,t=line.partition(' ')
            match=re.fullmatch(r'(المبرهنة\s+[٠-٩0-9]+)\s*[:—–-]?\s+(.+)',clean(t)) if marks=='###' else None
            if match:
                number_id=f'{0x76E10000+n:08X}'
                title_id=f'{0x76E20000+n:08X}'
                number=para(match.group(1),2)
                title=para(match.group(2),2,pid_override=title_id)
                blocks.extend([number,title])
                splits[number_id]=(title_id,number+title)
            else:blocks.append(para(t,1 if marks=='#' or clean(t)=='تمهيد' else 2))
        else:blocks.append(para(line))
        i+=1
    assert len(tables)==4 and expected[START]=='قبلي حجية المنطق'
    return ''.join(blocks).encode(),expected,tables,splits
def patch(path):
    with ZipFile(path) as z:old=z.read(DOC)
    oldroot=ET.fromstring(old)
    prior={p.get(W14+'paraId'):p for p in oldroot.iter(W+'p') if W14+'paraId' in p.attrib}
    raw,expected,tables,splits=render()
    if START in prior:
        # Migrate only the old combined captions; all other paragraph IDs and
        # existing text remain unchanged. The split is stable on regeneration.
        changes=[]
        for k,(title_id,xml) in splits.items():
            if title_id in prior:
                assert text(prior[k])==expected[k] and text(prior[title_id])==expected[title_id]
                continue
            combined=text(prior[k])
            assert re.fullmatch(re.escape(expected[k])+r'\s*[:—–-]?\s+'+re.escape(expected[title_id]),combined), (k,combined)
            changes.append((k,xml.encode()))
        # Upgrade the fourteen known objection separators in a deployed
        # copy without changing their substantive text or paragraph IDs.
        for k,newtext in expected.items():
            if not newtext.startswith('اعتراض ') or ': ' not in newtext:continue
            if k not in prior:continue
            oldtext=text(prior[k])
            if deployed_equivalent(oldtext,newtext,k):continue
            assert oldtext==newtext.replace(': ',' — ',1),(k,'unexpected objection text')
            pos=source_paragraphs(old,{k})[k]
            fragment=old[pos.start:pos.stop]
            sep=' — '.encode()
            assert sep in fragment,(k,'separator not in ordinary text run')
            changed=fragment.replace(sep,b': ',1)
            # Compare against the deployed paragraph using the document's full
            # namespace bindings rather than reparsing isolated prefixes.
            trial=old[:pos.start]+changed+old[pos.stop:]
            rr=ET.fromstring(trial)
            q=next(q for q in rr.iter(W+'p') if q.get(W14+'paraId')==k)
            assert text(q)==newtext,k
            changes.append((k,changed))
        if changes:
            loc=source_paragraphs(old,{k for k,_ in changes})
            for k,xml in sorted(changes,key=lambda item:loc[item[0]].start,reverse=True):
                old=old[:loc[k].start]+xml+old[loc[k].stop:]
            newroot=ET.fromstring(old)
            actual={p.get(W14+'paraId'):p for p in newroot.iter(W+'p') if W14+'paraId' in p.attrib}
            changed={k for k,_ in changes}
            assert all(ET.tostring(p)==ET.tostring(actual[k]) for k,p in prior.items() if k not in changed)
            assert all(k in actual and deployed_equivalent(text(actual[k]),v,k) for k,v in expected.items())
            tmp=path.with_suffix('.caption-tmp')
            with ZipFile(path) as z,ZipFile(tmp,'w') as out:
                out.comment=z.comment
                for info in z.infolist():out.writestr(copy(info),old if info.filename==DOC else z.read(info.filename))
            with ZipFile(tmp) as z:assert z.testzip() is None
            tmp.replace(path)
            print('Verified caption and objection separator migrations:',len(changes))
        else:
            bad=[]
            for k,v in expected.items():
                if k not in prior:
                    bad.append((k,'missing',v,[]))
                    continue
                actual=text(prior[k])
                if not deployed_equivalent(actual,v,k):
                    bad.append((k,actual,v,deployed_variants(v,k)))
            assert not bad,bad[:8]
        print('Prior logic chapter matches source.')
        return
    assert not set(expected)&set(prior)
    assert ANCHOR in prior
    loc=source_paragraphs(old,{ANCHOR})[ANCHOR]
    new=old[:loc.start]+raw+old[loc.start:]
    root=ET.fromstring(new)
    paras={p.get(W14+'paraId'):p for p in root.iter(W+'p') if W14+'paraId' in p.attrib}
    assert set(paras)==set(prior)|set(expected)
    assert list(prior)==[k for k in paras if k in prior]
    for k,p in prior.items():assert ET.tostring(p)==ET.tostring(paras[k]),k
    for k,t in expected.items():assert text(paras[k])==t,k
    assert paras[START].find(W+'pPr/'+W+'pStyle').get(W+'val')=='Heading3'
    body=list(root.find(W+'body'))
    at=next(i for i,p in enumerate(body) if p.get(W14+'paraId')==START)
    end=next(i for i,p in enumerate(body) if p.get(W14+'paraId')==ANCHOR)
    assert at<end
    actual=[p for p in body[at:end] if p.tag==W+'tbl']
    assert len(actual)==4
    for t,rows in zip(actual,tables):
        assert t.find(W+'tblPr/'+W+'bidiVisual') is not None
        assert [[text(cell) for cell in row.findall(W+'tc')] for row in t.findall(W+'tr')]==rows
        assert t.find(W+'tr/'+W+'trPr/'+W+'tblHeader') is not None
    for tag in (M+'oMath',W+'sectPr',W+'footnoteReference'):
        assert [ET.tostring(x) for x in oldroot.iter(tag)]==[ET.tostring(x) for x in root.iter(tag)]
    tmp=path.with_suffix('.priorlogic.tmp')
    with ZipFile(path) as z,ZipFile(tmp,'w') as out:
        out.comment=z.comment
        for member in z.infolist():out.writestr(copy(member),new if member.filename==DOC else z.read(member))
    with ZipFile(path) as a,ZipFile(tmp) as b:
        assert b.testzip() is None and a.namelist()==b.namelist()
        assert all(a.read(k)==b.read(k) for k in a.namelist() if k!=DOC)
    tmp.replace(path)
    print('Verified prior logic chapter before PriorMinusOne: paragraphs',len(expected),'native RTL proof tables',len(actual))
    print('All preceding and subsequent manuscript paragraphs, equations, footnote references, sections and non-document parts preserved.')
if __name__=='__main__':
    patch(Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/'edits/r2-reviewed.docx')
