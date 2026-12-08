#!/usr/bin/env python3
from zipfile import ZipFile
from lxml import etree as E
from pathlib import Path
from copy import copy
import argparse,json,hashlib,re

W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
DOC='word/document.xml'
TITLE_PREFIX='700B5'

TITLE='الوصل والفصل'
SUB='المنظومة في المعرفة والوجود والأخلاق'
SYSTEMA='Systema axiomaticum'
GERMAN='„Weil die systematische Einheit dasjenige ist, was gemeine Erkenntnis allererst zur Wissenschaft, d. i. aus einem bloßen Aggregat derselben ein System macht, …“'
ARABIC='«لأن الوحدة النسقية هي التي ترتقي بالمعرفة العادية إلى مرتبة العلم، أي تجعل من مجرد تجمعها سيستمًا…»'
REF='Immanuel Kant — Kritik der reinen Vernunft, A 832 / B 860'
TITLE_PID_SPECS={
 '700B5002':('Qahiri',46,False,True,'center',None,None),
 '700B5003':('Qahiri',20,False,True,'center',80,None),
 '700B5004':('EB Garamond',13,True,False,'center',360,None),
 '700B5005':('Traditional Arabic',17,False,True,'right',60,None),
 '700B5006':('EB Garamond',16,False,False,'right',60,None),
 '700B5007':('Traditional Arabic',17,False,True,'right',60,None),
 '700B5008':('EB Garamond',16,False,False,'right',60,None),
 '700B5009':('Traditional Arabic',17,False,True,'right',60,None),
 '700B500A':('EB Garamond',16,False,False,'right',60,None),
 '700B500B':('Traditional Arabic',17,False,True,'right',60,None),
 '700B500C':('EB Garamond',16,False,False,'right',60,None),
 '700B500D':('Traditional Arabic',17,False,True,'right',60,None),
 '700B500E':('EB Garamond',16,False,False,'right',60,None),
 '700B500F':('Amiri',17,False,True,'right',60,None),
 '700B5010':('EB Garamond',16,False,False,'right',60,None),
 '700B5011':('EB Garamond',13,True,False,'center',140,520),
 '700B5012':('Traditional Arabic',14,False,True,'center',120,None),
 '700B5013':('EB Garamond',11,False,False,'center',None,None),
}

def q(p,t):
    x=p.find(W+t)
    if x is None:x=E.SubElement(p,W+t)
    return x

def setv(p,t,v):
    x=q(p,t);x.set(W+'val',str(v));return x

def text(p):
    return ''.join(x.text or '' for x in p.iter(W+'t')).strip()

def set_run(r,font,size,italic=False,rtl=True):
    rp=r.find(W+'rPr')
    if rp is None:
        rp=E.Element(W+'rPr');r.insert(0,rp)
    rf=q(rp,'rFonts')
    for k in ('ascii','hAnsi','cs','eastAsia'):rf.set(W+k,font)
    setv(rp,'sz',size*2);setv(rp,'szCs',size*2)
    setv(rp,'b',0);setv(rp,'bCs',0)
    setv(rp,'rtl',1 if rtl else 0)
    setv(rp,'i',1 if italic else 0);setv(rp,'iCs',1 if italic else 0)
    col=q(rp,'color');col.set(W+'val','000000')
    return rp

def set_para(p,align='center',rtl=True,after=None,before=None):
    pp=p.find(W+'pPr')
    if pp is None:pp=E.Element(W+'pPr');p.insert(0,pp)
    setv(pp,'jc',align);setv(pp,'bidi',1 if rtl else 0);setv(pp,'keepNext',0)
    ind=q(pp,'ind');ind.set(W+'left','0');ind.set(W+'right','0');ind.set(W+'firstLine','0')
    sp=q(pp,'spacing');sp.set(W+'line','252');sp.set(W+'lineRule','auto')
    if after is not None:sp.set(W+'after',str(after))
    if before is not None:sp.set(W+'before',str(before))
    return pp

def spec_for(pid,t=None):
    return TITLE_PID_SPECS.get(pid)

def patch(inp,out,report):
    with ZipFile(inp) as z:
        root=E.fromstring(z.read(DOC),E.XMLParser(remove_blank_text=False,huge_tree=True))
        changed=[];title_ids=[]
        for p in root.iter(W+'p'):
            pid=p.get(W14+'paraId') or ''
            if not pid.startswith(TITLE_PREFIX):continue
            title_ids.append(pid)
            t=text(p)
            spec=spec_for(pid,t)
            if spec is None:
                # spacer and trailing page break keep their generated geometry
                continue
            font,size,italic,rtl,align,after,before=spec
            set_para(p,align,rtl,after,before)
            for r in p.iter(W+'r'):set_run(r,font,size,italic,rtl)
            changed.append((pid,t,font,size,italic,rtl,align))
        assert title_ids, 'inner title page not found'
        expected=3+6+6+3
        assert len(changed)==expected,(len(changed),changed)
        xml=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
        with ZipFile(out,'w') as o:
            o.comment=z.comment
            for info in z.infolist():
                o.writestr(copy(info),xml if info.filename==DOC else z.read(info.filename))
    result={'status':'repaired','title_paragraphs_seen':len(title_ids),'styled_elements':len(changed),'protected_prefix':TITLE_PREFIX,'spec':{
      'title':'Qahiri 46pt','subtitle':'Qahiri 20pt','systema':'EB Garamond Italic 13pt',
      'labels_I_V':'Traditional Arabic 17pt','label_VI':'Amiri 17pt','roman_numerals':'EB Garamond 16pt',
      'german_epigraph':'EB Garamond Italic 13pt','arabic_epigraph':'Traditional Arabic 14pt','reference':'EB Garamond 11pt'
    },'sha256':hashlib.sha256(Path(out).read_bytes()).hexdigest()}
    Path(report).write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(result,ensure_ascii=False))
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('input');ap.add_argument('output');ap.add_argument('--report',required=True);a=ap.parse_args();patch(a.input,a.output,a.report)
