#!/usr/bin/env python3
from __future__ import annotations
import argparse,json,re
from collections import Counter
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
from proof_explanation_appendix import TITLE, find_contents, verify_archive
from apply_proposition_proof_signals import index_by_pid,signal_ids,verify
from remove_ai_prose_patterns import internal_status_cleanup,first_three_formulaic_cleanup,direct_style_cleanup
ROOT=Path(__file__).resolve().parents[1]
MANIFEST=ROOT/'review/proposition-proof-signals-0-9.json'
DOC='word/document.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
BANNED=[re.compile(r'ليس[^.،؛]{0,90}\bبل\b'),re.compile(r'لا[^.،؛]{0,90}\bبل\b'),re.compile(r'لا[^.،؛]{0,90}\bو?إنما\b'),re.compile(r'ومن هذه الجهة'),re.compile(r'وبحسب هذا الاعتبار'),re.compile(r'ومن هنا'),re.compile(r'فإن قيل'),re.compile(r'وقد يقال'),re.compile(r'قد يعترض'),re.compile(r'والجواب')]
def text_of(node):return ''.join(t.text or '' for t in node.iter(W+'t')).strip()
def layout(p,heading,pid):
    pr=p.find(W+'pPr');assert pr is not None,(pid,'pPr')
    st=pr.find(W+'pStyle');assert st is not None and st.get(W+'val')==('Heading3' if heading else 'Normal'),(pid,'style')
    jc=pr.find(W+'jc');assert jc is not None and jc.get(W+'val')=='center',(pid,'jc')
    bidi=pr.find(W+'bidi');assert bidi is not None,(pid,'bidi')
    for r in p.iter(W+'r'):
        if not text_of(r):continue
        for tag in ('b','bCs'):
            x=r.find(W+'rPr/'+W+tag);b=x is not None and x.get(W+'val','1') in ('1','true','on')
            assert b==heading,(pid,tag,b)
def main():
    ap=argparse.ArgumentParser();ap.add_argument('docx',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
    data=json.loads(MANIFEST.read_text(encoding='utf-8'))
    with ZipFile(a.docx) as z:root=E.fromstring(z.read(DOC),E.XMLParser(remove_blank_text=False,huge_tree=True))
    archived=find_contents(root.find(W+"body")) is not None
    if archived: verify_archive(root)
    else: verify(root,data)
    by=index_by_pid(root);records=[];sentences=Counter()
    for i,s in enumerate(data['sections']):
        pids=signal_ids(i,len(s['paras']));expected=[TITLE if archived else data['title'],*s['paras']]
        assert len(s['paras'])>=5,(s['number'],'too short')
        for k,e in zip(pids,expected):
            t=text_of(by[k]);assert t==e,(s['number'],k,'source drift')
            cleaned=direct_style_cleanup(first_three_formulaic_cleanup(internal_status_cleanup(e)))
            assert cleaned==e,(s['number'],k,'not stable under prose cleanup',e,cleaned)
            layout(by[k],k==pids[0],k)
            if k!=pids[0]:
                for rg in BANNED:assert not rg.search(t),(s['number'],k,rg.pattern)
                for sentence in re.split(r'[.!؟]',t):
                    n=re.sub(r'[^\w ]','',sentence).strip()
                    if len(n.split())>=9:sentences[n]+=1
        records.append({'proposition':s['number'],'legacy':s['legacy'],'before':s['before'],'paragraph_count':len(s['paras']),'ids':pids})
    assert all(v==1 for v in sentences.values()),[k for k,v in sentences.items() if v>1]
    assert len(records)==10
    result={'status':'verified','range':'propositions-0-9','signals':10,'records':records}
    a.report.parent.mkdir(parents=True,exist_ok=True);a.report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(json.dumps(result,ensure_ascii=False))
if __name__=='__main__':main()
