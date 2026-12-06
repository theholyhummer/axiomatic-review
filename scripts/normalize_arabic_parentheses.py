#!/usr/bin/env python3
"""Fix RTL paragraph/run layout of Arabic prose containing parentheses.

Logical text, field codes, mathematical objects and the archived source are immutable.
"""
from pathlib import Path
from zipfile import ZipFile
from copy import copy
from xml.parsers import expat
from xml.etree import ElementTree as ET
import json, re, unicodedata, sys, hashlib
from xml.sax.saxutils import escape

W='http://schemas.openxmlformats.org/wordprocessingml/2006/main '
W14='http://schemas.microsoft.com/office/word/2010/wordml paraId'
NS='{'+W.strip()+'}'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
PARTS={'word/document.xml','word/footnotes.xml','word/endnotes.xml'}
P_AFTER=('adjustRightInd','snapToGrid','spacing','ind','contextualSpacing','mirrorIndents','suppressOverlap','jc','textDirection','textAlignment','textboxTightWrap','outlineLvl','divId','cnfStyle','rPr','sectPr','pPrChange')
R_AFTER=('cs','em','lang','eastAsianLayout','specVanish','oMath','rPrChange')
def arabic(s):
    return any(unicodedata.bidirectional(c)=='AL' for c in s)
def latin(s):
    return any(unicodedata.bidirectional(c)=='L' for c in s)
def set_flag(block, outer, props, flag, following, enabled=True):
    opening=re.match(rb'<w:'+outer.encode()+rb'(?=[\s>])[^>]*>',block)
    assert opening
    at=opening.end()
    prop=props.encode()
    tag=b'<w:'+flag.encode()+(b'/>' if enabled else b' w:val="0"/>')
    m=re.match(rb'<w:'+prop+rb'(?:\s[^>]*)?(?:/>|>.*?</w:'+prop+rb'>)',block[at:],re.S)
    if not m:
        return block[:at]+b'<w:'+prop+b'>'+tag+b'</w:'+prop+b'>'+block[at:]
    old=m.group()
    if b'<w:'+prop+b'Change' in old:
        return block
    if old.endswith(b'/>') and b'</w:'+prop+b'>' not in old:
        # Preserve every attribute on a self-closing property container while
        # expanding it to hold the direction flag. Dropping attributes here
        # changes non-directional Word XML such as rsid metadata.
        new=old[:-2]+b'>'+tag+b'</w:'+prop+b'>'
    else:
        start=old.index(b'>')+1
        inner=old[start:-len(b'</w:'+prop+b'>')]
        existing=re.compile(rb'<w:'+flag.encode()+rb'(?=[\s/>])[^>]*/>')
        # In paragraph properties a section-property subtree may itself contain
        # <w:bidi>. That node governs the section and must never be mistaken for
        # the direct paragraph <w:bidi>. Direct pPr properties precede sectPr.
        search_inner=inner
        if prop==b'pPr':
            sect=inner.find(b'<w:sectPr')
            if sect>=0:search_inner=inner[:sect]
        direct=existing.search(search_inner)
        if direct:
            new=old[:start]+inner[:direct.start()]+tag+inner[direct.end():]+b'</w:'+prop+b'>'
        else:
            nextprop=re.search(rb'<w:(?:'+b'|'.join(x.encode() for x in following)+rb')(?=[\s/>])',inner)
            pos=nextprop.start() if nextprop else len(inner)
            new=old[:start]+inner[:pos]+tag+inner[pos:]+b'</w:'+prop+b'>'
    return block[:at]+new+block[at+len(old):]

def inspect(xml):
    parser=expat.ParserCreate(namespace_separator=' ')
    stack=[]; ps=[]; rs=[]; out=[]
    def start(tag, attrs):
        parent=stack[-1] if stack else ''
        stack.append(tag)
        at=parser.CurrentByteIndex
        if tag==W+'p':
            ps.append(dict(id=attrs.get(W14),start=at,text=[],runs=[],field=False,protected=any(' drawing' in x or ' pict' in x or ' txbxContent' in x for x in stack[:-1])))
        if not ps:return
        if tag in (W+'fldChar',W+'instrText',W+'fldSimple',W+'del',W+'ins'):
            ps[-1]['field']=True
        if tag==W+'r':
            rs.append(dict(p=ps[-1],start=at,text=[],direct=parent in (W+'p',W+'hyperlink')))
    def chars(s):
        if not ps or not stack or stack[-1]!=W+'t':return
        ps[-1]['text'].append(s)
        if rs and rs[-1]['p'] is ps[-1]:
            rs[-1]['text'].append(s)
    def end(tag):
        if tag==W+'r' and rs:
            run=rs.pop()
            at=parser.CurrentByteIndex
            if run['direct'] and xml.startswith(b'</w:r>',at):
                run['stop']=at+6
                run['text']=''.join(run['text'])
                run['p']['runs'].append(run)
        if tag==W+'p':
            p=ps.pop()
            at=parser.CurrentByteIndex
            if xml.startswith(b'</w:p>',at):
                p['stop']=at+6
                p['text']=''.join(p['text'])
                out.append(p)
        stack.pop()
    parser.StartElementHandler=start;parser.CharacterDataHandler=chars;parser.EndElementHandler=end
    parser.Parse(xml,True)
    return out

def eligible(p):
    s=p['text']
    return (not p['field'] and not p['protected']
        and not (p['id'] or '').startswith(('700B50','700C60','700C61'))
        and arabic(s) and ('(' in s or ')' in s))

def balance(s):
    depth=0
    for c in s:
        if c=='(':depth+=1
        elif c==')':
            depth-=1
            if depth<0:return False
    return depth==0

def symbol_spans(p):
    # The photographed mixed-script formula must retain its logical LTR order.
    # Only identify exact tokens, never reorder Arabic or edit logical text.
    if 'T(π)' not in p['text']:
        return []
    return [m.span() for m in re.finditer(r'T\(π\)|(?<!\S)π(?!\S)',p['text'])]

def positioned_runs(p):
    runs=sorted(p['runs'],key=lambda r:r['start'])
    if ''.join(r['text'] for r in runs)!=p['text']:
        return []
    offset=0
    out=[]
    for run in runs:
        end=offset+len(run['text'])
        out.append((offset,end,run))
        offset=end
    return out

def isolate_mixed_symbols(xml):
    # Split only plain direct text runs at verified symbolic boundaries. Preserve
    # original properties, logical text, math objects and other XML verbatim.
    edits=[]
    for p in inspect(xml):
        if not eligible(p):continue
        spans=symbol_spans(p)
        if not spans:continue
        for a,b,r in positioned_runs(p):
            cuts=sorted({x-a for pair in spans for x in pair if a<x<b})
            if not cuts:continue
            raw=xml[r['start']:r['stop']]
            match=re.fullmatch(rb'(<w:r(?=[\s>])[^>]*>)(<w:rPr(?:\s[^>]*)?(?:/>|>.*?</w:rPr>))?(<w:t(?:\s[^>]*)?>)([^<]*)(</w:t></w:r>)',raw,re.S)
            if not match or b'<w:rPrChange' in raw:continue
            head,props,opening,encoded,closing=match.groups()
            if (ET.fromstring(b'<t>'+encoded+b'</t>').text or '')!=r['text']:continue
            if b'xml:space=' not in opening:
                opening=opening[:-1]+b' xml:space="preserve">'
            points=[0,*cuts,len(r['text'])]
            chunks=[head+(props or b'')+opening+escape(r['text'][x:y]).encode('utf-8')+closing for x,y in zip(points,points[1:])]
            edits.append((r['start'],r['stop'],b''.join(chunks)))
    result=[];pos=0
    for a,b,new in sorted(edits):
        assert a>=pos
        result.extend((xml[pos:a],new));pos=b
    return b''.join([*result,xml[pos:]])

def symbol_run_starts(p):
    spans=symbol_spans(p)
    if not spans:return set()
    out=set()
    for a,b,r in positioned_runs(p):
        t=r['text']
        if not t.strip():continue
        lo=a+len(t)-len(t.lstrip())
        hi=a+len(t.rstrip())
        if any(x<=lo and hi<=y for x,y in spans):
            out.add(r['start'])
    return out

def transform(xml, report=None):
    xml=isolate_mixed_symbols(xml)
    edits=[]
    for p in inspect(xml):
        if not eligible(p):continue
        if report is not None:
            report['eligible']+=1
            if not balance(p['text']):
                report['unbalanced'].append({'id':p['id'],'text':p['text']})
        a,b=p['start'],p['stop']
        old=xml[a:b]
        # Descendant paragraphs in drawings are protected. Never replace a nested
        # paragraph from the outer paragraph's span.
        if re.search(rb'<w:p(?=[\s>])',old[old.index(b'>')+1:]):continue
        pieces=[];end=a
        symbols=symbol_run_starts(p)
        for run in sorted(p['runs'],key=lambda x:x['start']):
            t=run['text']
            is_symbol=run['start'] in symbols
            if not is_symbol:
                if not t.strip() or latin(t):continue
                # Arabic and numeric/neutral citation runs, including split brackets.
                if not arabic(t) and not any(c.isdigit() or c in '()،؛:.-–٫' for c in t):continue
            x,y=run['start'],run['stop']
            assert x>=end and y<=b
            pieces.extend((xml[end:x],set_flag(xml[x:y],'r','rPr','rtl',R_AFTER,enabled=not is_symbol)))
            end=y
        pieces.append(xml[end:b])
        new=set_flag(b''.join(pieces),'p','pPr','bidi',P_AFTER)
        if old!=new:
            edits.append((a,b,new))
            if report is not None:report['changed']+=1
        if report is not None and p['id']=='023A6FED':
            report['reported_paragraph']={'text':p['text'],'changed':old!=new}
    end=0;pieces=[]
    for a,b,new in sorted(edits):
        assert a>=end
        pieces.extend((xml[end:a],new));end=b
    return b''.join([*pieces,xml[end:]])

def signature(raw):
    root=ET.fromstring(raw)
    # All elements/attributes except the two intended direction flags must be
    # invariant. Empty property containers created solely for those flags are
    # ignored, but original non-directional properties remain in the signature.
    for p in root.iter(NS+'p'):
        prop=p.find(NS+'pPr')
        if prop is not None:
            for n in list(prop):
                if n.tag==NS+'bidi':prop.remove(n)
            if not len(prop) and not prop.attrib and not (prop.text or '').strip():p.remove(prop)
        for run in p.findall(NS+'r')+[r for h in p.findall(NS+'hyperlink') for r in h.findall(NS+'r')]:
            prop=run.find(NS+'rPr')
            if prop is not None:
                for n in list(prop):
                    if n.tag==NS+'rtl':prop.remove(n)
                if not len(prop) and not prop.attrib and not (prop.text or '').strip():run.remove(prop)
    # Compare XML semantically rather than through ElementTree serialization.
    # Namespace-prefix allocation, empty-element spelling and indentation-only
    # whitespace are lexical details. Text-bearing Word/math elements remain
    # byte-for-byte significant in the structural signature.
    text_sensitive={NS+'t',NS+'instrText',NS+'delText',M+'t'}
    def content(value,tag,tail=False):
        if value is None:return ''
        if tail:
            return '' if not value.strip() else value
        if tag not in text_sensitive and not value.strip():
            return ''
        return value
    def freeze(node):
        return (
            node.tag,
            tuple(sorted(node.attrib.items())),
            content(node.text,node.tag),
            content(node.tail,node.tag,True),
            tuple(freeze(child) for child in list(node)),
        )
    return freeze(root)

def first_signature_difference(a,b,path='root'):
    if a[0]!=b[0]:return f'{path}: tag {a[0]!r} != {b[0]!r}'
    if a[1]!=b[1]:return f'{path}/{a[0]}: attrs {a[1]!r} != {b[1]!r}'
    if a[2]!=b[2]:return f'{path}/{a[0]}: text {a[2]!r} != {b[2]!r}'
    if a[3]!=b[3]:return f'{path}/{a[0]}: tail {a[3]!r} != {b[3]!r}'
    ca,cb=a[4],b[4]
    if len(ca)!=len(cb):return f'{path}/{a[0]}: child-count {len(ca)} != {len(cb)}'
    for i,(x,y) in enumerate(zip(ca,cb)):
        d=first_signature_difference(x,y,f'{path}/{a[0]}[{i}]')
        if d:return d
    return None

def verify(old,new):
    a_sig=signature(isolate_mixed_symbols(old))
    b_sig=signature(new)
    if a_sig!=b_sig:
        raise AssertionError('Non-directional Word XML changed: '+(first_signature_difference(a_sig,b_sig) or 'unknown structural difference'))
    assert transform(new)==new,'RTL transformation is not idempotent'
    a,b=ET.fromstring(old),ET.fromstring(new)
    assert [ET.tostring(x) for x in a.iter(M+'oMath')]==[ET.tostring(x) for x in b.iter(M+'oMath')]
    assert [(p.get('{http://schemas.microsoft.com/office/word/2010/wordml}paraId'),''.join(t.text or '' for t in p.iter(NS+'t'))) for p in a.iter(NS+'p')]==[(p.get('{http://schemas.microsoft.com/office/word/2010/wordml}paraId'),''.join(t.text or '' for t in p.iter(NS+'t'))) for p in b.iter(NS+'p')]

def patch(path, report_path=None):
    path=Path(path)
    assert path.name!='r2.docx'
    tmp=path.with_name(path.name+'.rtl-tmp')
    reports={}
    try:
        with ZipFile(path) as old,ZipFile(tmp,'w') as out:
            out.comment=old.comment
            for item in old.infolist():
                data=old.read(item.filename)
                if item.filename in PARTS:
                    report=dict(eligible=0,changed=0,unbalanced=[])
                    updated=transform(data,report)
                    verify(data,updated)
                    reports[item.filename]=report
                else:updated=data
                out.writestr(copy(item),updated)
        with ZipFile(path) as old,ZipFile(tmp) as new:
            assert new.testzip() is None and old.namelist()==new.namelist()
            assert all(old.read(n)==new.read(n) for n in old.namelist() if n not in PARTS)
            assert all(new.read(n)==transform(old.read(n)) for n in old.namelist() if n in PARTS)
        if report_path:
            Path(report_path).write_text(json.dumps(reports,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
        tmp.replace(path)
        for name,rep in reports.items():
            print(name,'Arabic paragraphs with parentheses:',rep['eligible'],'direction updated:',rep['changed'],'unbalanced logical text (not guessed):',len(rep['unbalanced']))
        assert 'reported_paragraph' in reports['word/document.xml'], 'Screenshot anchor not found'
        print('Screenshot anchor 023A6FED:',reports['word/document.xml']['reported_paragraph'])
        print('Verified unchanged logical text, paragraph anchors, equations, package members and other XML; idempotent RTL correction.')
    finally:tmp.unlink(missing_ok=True)

def test():
    raw=('<w:document xmlns:w="http://schemas.openxmlformats.org/wordprocessingml/2006/main" xmlns:m="http://schemas.openxmlformats.org/officeDocument/2006/math"><w:body>'
    '<w:p><w:pPr><w:bidi w:val="0"/><w:jc w:val="both"/></w:pPr><w:r><w:rPr><w:rtl w:val="0"/></w:rPr><w:t>12 الطرف المحفوظ </w:t></w:r><w:r><w:t>(</w:t></w:r><w:r><w:t>4</w:t></w:r><w:r><w:t>)</w:t></w:r><w:r><w:t> عين ما تناولته جهة تقرير ح (ت2)</w:t></w:r><w:r><w:t> (Lean)</w:t></w:r><m:oMath><m:r><m:t>P(x)</m:t></m:r></m:oMath></w:p>'
    '<w:p><w:pPr w:rsidP="00ABCDEF"/><w:r><w:rPr w:rsidRPr="00112233"/><w:t>نص عربي (4)</w:t></w:r></w:p>'
    '<w:p><w:pPr><w:sectPr><w:bidi w:val="1"/></w:sectPr></w:pPr><w:r><w:t>نص عربي بقسم مستقل (5)</w:t></w:r></w:p>'
    '<w:p><w:r><w:t>English (4)</w:t></w:r></w:p></w:body></w:document>').encode()
    new=transform(raw);verify(raw,new)
    root=ET.fromstring(new)
    p=list(root.iter(NS+'p'))[0]
    assert p.find(NS+'pPr/'+NS+'bidi') is not None
    runs=p.findall(NS+'r')
    assert all(r.find(NS+'rPr/'+NS+'rtl') is not None for r in runs[:5])
    assert runs[5].find(NS+'rPr') is None
    attrp=list(root.iter(NS+'p'))[1]
    assert attrp.find(NS+'pPr').get(NS+'rsidP')=='00ABCDEF'
    assert attrp.find(NS+'r').find(NS+'rPr').get(NS+'rsidRPr')=='00112233'
    sectp=list(root.iter(NS+'p'))[2]
    assert sectp.find(NS+'pPr/'+NS+'bidi') is not None
    assert sectp.find(NS+'pPr/'+NS+'sectPr/'+NS+'bidi').get(NS+'val')=='1'
    assert list(root.iter(NS+'p'))[3].find(NS+'pPr') is None
    print('Regression passed: numbered Arabic step, split citation parentheses, Latin token, inline equation, self-closing property attributes, section bidi preservation, unchanged logical text and idempotence.')
    mixed=('<w:document xmlns:w="http://schemas.openxmlformats.org/wordprocessingml/2006/main"><w:body>'
           '<w:p><w:r><w:t>لكل π يوجد T(</w:t></w:r><w:r><w:t>π</w:t></w:r>'
           '<w:r><w:t>) يثبت الضرورة (صياغة رمزية).</w:t></w:r></w:p>'
           '<w:p><w:r><w:t>يوجد T(π) يثبت المطلوب (9).</w:t></w:r></w:p>'
           '</w:body></w:document>').encode()
    fixed=transform(mixed);verify(mixed,fixed)
    for p in inspect(fixed):
        selected=symbol_run_starts(p)
        assert selected
        for r in p['runs']:
            if r['start'] in selected:
                assert b'<w:rtl w:val="0"/>' in fixed[r['start']:r['stop']]
    assert b'<w:rtl/>' in fixed
    print('Mixed Arabic and T(pi) regression passed: explicit LTR symbolic spans, unchanged logical text.')
if __name__=='__main__':
    if len(sys.argv)==2 and sys.argv[1]=='--test':test()
    else:patch(sys.argv[1],sys.argv[2] if len(sys.argv)>2 else None)
