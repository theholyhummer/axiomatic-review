#!/usr/bin/env python3
from zipfile import ZipFile
from lxml import etree as E
from pathlib import Path
import argparse,json,hashlib,re
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
DOC='word/document.xml';CHAPTER_PID='7E455330';SUBTITLE_PID='0983184C';END_PID='18BD28BE'
DIGITS=str.maketrans('0123456789','٠١٢٣٤٥٦٧٨٩')
def text(p):return ''.join(x.text or '' for x in p.iter(W+'t')).strip()
def pid(p):return p.get(W14+'paraId') if p.tag==W+'p' else None
def style(p):
    x=p.find(W+'pPr/'+W+'pStyle');return x.get(W+'val') if x is not None else None
def ar(n):return str(n).translate(DIGITS)
def main():
    ap=argparse.ArgumentParser();ap.add_argument('docx',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
    with ZipFile(a.docx) as z:
        root=E.fromstring(z.read(DOC),E.XMLParser(huge_tree=True));body=root.find(W+'body');children=list(body)
        ci=next(i for i,x in enumerate(children) if pid(x)==CHAPTER_PID)
        si=next(i for i,x in enumerate(children) if pid(x)==SUBTITLE_PID)
        ei=next(i for i,x in enumerate(children) if pid(x)==END_PID)
        assert ci<si<ei,(ci,si,ei)
        region=[x for x in children[si+1:ei] if x.tag==W+'p']
        rows=[(pid(p),style(p),text(p)) for p in region if text(p)]
        headings=[t for _,s,t in rows if s=='Heading3']
        expected=[f'الوصل {ar(i)}' for i in range(47,57)]
        actual=[t for t in headings if re.fullmatch(r'الوصل\s+[٠-٩0-9]+',t)]
        assert actual==expected,(actual,expected)
        assert not [t for t in headings if re.match(r'القضي[ةه]\s+',t)],headings
        assert headings[0]=='تمهيد باب الاخلاق',headings[:3]
        for section in [
          'القسم الاول في مراتب المعرفة والوجود والعمل',
          'القسم الثاني في انفراد العقل وحدود البرهان عليه',
          'القسم الثالث في العلوم التجريبية وعلم النفس',
          'القسم الرابع في نفي الالزام الاخلاقي الموضوعي',
          'القسم الخامس في المصلحة الفردية والترجيح العملي'
        ]:assert section in headings,section
        joined='\n'.join(t for _,_,t in rows)
        for required in [
          'لا يثبت للعقل الحالي حق قبول حكم وجود عقل اخر',
          'لا يستخرج من هذه النتيجة وحدها سلب وجود ذلك العقل',
          'الانفراد الوجودي لم يثبت بعد',
          'مبدأ الاستيفاء الادراكي هو الجسر الوجودي الحاسم',
          'لا يثبت علم النفس الحسي بوصفه علما كاشفا',
          'لا يستخرج ينبغي من هو كائن بمجرده',
          'المصلحة الفردية تصلح مبدأ لترجيح اداتي',
          'اما الانفراد الوجودي للعقل فيتوقف على اغلاق مبدأ الاستيفاء في الوصل 50'
        ]:assert required in joined,required
        for stale in ['يواجه المتفلسفُ في تأسيس الأخلاق خمسَ مشكلاتٍ مترابطة','وكذلك سيكون استكمالًا من وصل 35']:
            assert stale not in joined,stale
        pids=[p for p,_,_ in rows];assert len(pids)==len(set(pids)),len(pids)
        assert pid(children[ei])==END_PID
    report={'status':'verified','connections':list(range(47,57)),'connection_count':10,'proposition_headings':0,'section_headings':5,'knowledge_existence_bridge_kept_explicit':True,'ontological_solipsism_not_smuggled_from_epistemic_failure':True,'terminal_section_anchor_preserved':True,'sha256':hashlib.sha256(a.docx.read_bytes()).hexdigest()}
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(json.dumps(report,ensure_ascii=False))
if __name__=='__main__':main()
