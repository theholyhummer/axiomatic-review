#!/usr/bin/env python3
from zipfile import ZipFile
from lxml import etree as E
from pathlib import Path
from copy import copy
import argparse,json,hashlib

ROOT=Path(__file__).resolve().parents[1]
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
XML='{http://www.w3.org/XML/1998/namespace}'
DOC='word/document.xml'
CHAPTER_PID='7E455330'
SUBTITLE_PID='0983184C'
END_PID='18BD28BE'
GEN_PREFIX='A47'
DIGITS=str.maketrans('0123456789','٠١٢٣٤٥٦٧٨٩')

def text(p):
    return ''.join(x.text or '' for x in p.iter(W+'t')).strip()

def pid(p):
    return p.get(W14+'paraId') if p.tag==W+'p' else None

def pstyle(p,sid):
    pp=E.SubElement(p,W+'pPr')
    ps=E.SubElement(pp,W+'pStyle');ps.set(W+'val',sid)
    return pp

def paragraph(txt,sid,pid_value):
    p=E.Element(W+'p');p.set(W14+'paraId',pid_value)
    pstyle(p,sid)
    r=E.SubElement(p,W+'r')
    t=E.SubElement(r,W+'t')
    if txt[:1].isspace() or txt[-1:].isspace():t.set(XML+'space','preserve')
    t.text=txt
    return p

def blank(pid_value):
    p=E.Element(W+'p');p.set(W14+'paraId',pid_value);pstyle(p,'Normal');return p

def ar(n):return str(n).translate(DIGITS)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('input',type=Path);ap.add_argument('output',type=Path)
    ap.add_argument('--report',type=Path,required=True)
    a=ap.parse_args()
    spec=json.loads((ROOT/'review/ethics-connections.json').read_text(encoding='utf-8'))
    with ZipFile(a.input) as z:
        root=E.fromstring(z.read(DOC),E.XMLParser(remove_blank_text=False,huge_tree=True))
        body=root.find(W+'body');children=list(body)
        chapter=next(x for x in children if pid(x)==CHAPTER_PID)
        subtitle=next(x for x in children if pid(x)==SUBTITLE_PID)
        terminal=next(x for x in children if pid(x)==END_PID)
        ci=body.index(chapter);si=body.index(subtitle);ei=body.index(terminal)
        assert ci<si<ei,(ci,si,ei)
        old_region=list(body)[si+1:ei]
        old_text=[text(x) for x in old_region if x.tag==W+'p' and text(x)]
        # Remove only the old ethics prose. The terminal paragraph carries the
        # section boundary used by the running-head workflow and stays exact.
        for x in old_region:body.remove(x)
        used={p.get(W14+'paraId') for p in root.iter(W+'p') if p.get(W14+'paraId')}
        counter=1
        generated=[]
        def nextpid():
            nonlocal counter
            while True:
                value=f'{GEN_PREFIX}{counter:05X}'
                counter+=1
                if value not in used:
                    used.add(value);return value
        def add(txt,sid='Normal'):
            p=paragraph(txt,sid,nextpid());generated.append(p);return p
        add('تمهيد باب الاخلاق','Heading3')
        add('يستكمل هذا الباب سلسلة الوصول السابقة ولا يعيد ما ثبت في الوصلين 32 و35. مادة الباب ثلاث رتب تحفظ حدودها: المعرفة من جهة حق القبول والكشف والوجود من جهة التحقق والعمل من جهة ترجيح الفعل بحسب غاية. وكل انتقال بين رتبتين يطلب جسرا مصرحا ولا يقوم مجرد سقوط دليل مقام نفي موضوعه.')
        for section in spec['sections']:
            add(section['title'],'Heading3')
            for conn in section['connections']:
                add(f"الوصل {ar(conn['number'])}",'Heading3')
                add(conn['title'],'Heading3')
                for para in conn['paragraphs']:add(para,'Normal')
                generated.append(blank(nextpid()))
        insert_at=body.index(terminal)
        for p in generated:
            body.insert(insert_at,p);insert_at+=1
        xml=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
        with ZipFile(a.output,'w') as out:
            out.comment=z.comment
            for info in z.infolist():
                out.writestr(copy(info),xml if info.filename==DOC else z.read(info.filename))
    result={
      'status':'applied',
      'chapter_anchor':CHAPTER_PID,
      'terminal_anchor_preserved':END_PID,
      'old_nonempty_paragraphs_removed':len(old_text),
      'generated_paragraphs':len(generated),
      'sections':len(spec['sections']),
      'connections':[c['number'] for s in spec['sections'] for c in s['connections']],
      'unit_word':'الوصل',
      'proposition_headings_added':0,
      'ontological_bridge_connection':50,
      'knowledge_to_existence_guard_connection':49,
      'sha256':hashlib.sha256(a.output.read_bytes()).hexdigest()
    }
    a.report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(result,ensure_ascii=False))
if __name__=='__main__':main()
