#!/usr/bin/env python3
from __future__ import annotations
import argparse,json,re
from collections import Counter
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
from proof_explanation_appendix import TITLE, find_contents, verify_archive, published_description
from apply_preliminaries_proof_signals import index_by_pid, signal_ids, verify_signal_block
from remove_ai_prose_patterns import internal_status_cleanup, first_three_formulaic_cleanup, direct_style_cleanup
ROOT=Path(__file__).resolve().parents[1]
MANIFEST=ROOT/'review/preliminaries-proof-signals.json'; DOC='word/document.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'; W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
BANNED=[re.compile(r'ليس[^.،؛]{0,90}\bبل\b'),re.compile(r'لا[^.،؛]{0,90}\bبل\b'),re.compile(r'لا[^.،؛]{0,90}\bو?إنما\b'),re.compile(r'(?<!\w)(?:و|ف)?لا\s+مجرد\b'),re.compile(r'ومن هذه الجهة'),re.compile(r'وبحسب هذا الاعتبار'),re.compile(r'ومن هنا'),re.compile(r'فإن قيل'),re.compile(r'وقد يقال'),re.compile(r'قد يعترض'),re.compile(r'والجواب'),re.compile(r'(?<![\u0621-\u064A])عين(?=\s)'),re.compile(r'يمس')]
def text_of(node): return ''.join(t.text or '' for t in node.iter(W+'t')).strip()
SENTENCE = re.compile(r'[.!؟]')
CLAUSE = re.compile(r'[،؛]')


def verify_layout(paragraph, heading, pid):
    properties = paragraph.find(W+'pPr')
    assert properties is not None, (pid, 'missing paragraph properties')
    for tag, value in (('pStyle', 'Heading3' if heading else 'Normal'),
                       ('bidi', '1'), ('jc', 'center')):
        prop = properties.find(W+tag)
        assert prop is not None and prop.get(W+'val', '1') == value, (pid, tag, value)
    if heading:
        keep = properties.find(W+'keepNext')
        assert keep is not None and keep.get(W+'val', '1') == '1', (pid, 'detached heading')
    for run in paragraph.iter(W+'r'):
        if not text_of(run):
            continue
        for tag in ('b', 'bCs'):
            bold = run.find(W+'rPr/'+W+tag)
            is_bold = bold is not None and bold.get(W+'val', '1') in ('1', 'true', 'on')
            assert is_bold == heading, (pid, tag, 'incorrect weight')


def main():
    ap=argparse.ArgumentParser(); ap.add_argument('docx',type=Path); ap.add_argument('--report',type=Path,required=True); a=ap.parse_args()
    data=json.loads(MANIFEST.read_text(encoding='utf-8'))
    with ZipFile(a.docx) as z: root=E.fromstring(z.read(DOC),E.XMLParser(remove_blank_text=False,huge_tree=True))
    archived=find_contents(root.find(W+"body")) is not None
    if archived: verify_archive(root)
    else: verify_signal_block(root, data)
    by=index_by_pid(root); records=[]; sentences=Counter()
    for i,s in enumerate(data['sections']):
        pids=signal_ids(i,len(s['paras'])); expected=[TITLE if archived else data['title'],*s['paras']]; actual=[]
        for pid,e in zip(pids,expected):
            assert pid in by,(i,pid); t=text_of(by[pid]); actual.append(t)
            cleaned=direct_style_cleanup(first_three_formulaic_cleanup(internal_status_cleanup(e)))
            assert cleaned==e,(i,pid,'proof signal is not stable under final prose cleanup',e,cleaned)
            assert t==e,(i,pid,'proof signal changed from canonical source',t,e)
            verify_layout(by[pid], pid==pids[0], pid)
            if pid!=pids[0]:
                for rg in BANNED: assert not rg.search(t),(i,pid,rg.pattern,t)
                for m in re.finditer(r'(?<!\w)راجع\b',t):
                    left=t.rfind('(',0,m.start()); right=t.find(')',m.end()); assert left>=0 and right>m.end(),(i,pid,'راجع خارج قوسين',t)
        assert len(s['paras'])>=4,(i,'proof signal must explain the actual proof in several paragraphs')
        for t in actual[1:]:
            for sent in SENTENCE.split(t):
                coordinated = sum(part.strip().startswith('و') for part in CLAUSE.split(sent)[1:])
                assert coordinated <= 2, (i, 'stacked rhythmic coordination', sent)
                normalized = re.sub(r'[^\w ]', '', sent).strip()
                if len(normalized.split()) >= 8:
                    sentences[normalized] += 1
        cues=sum(sum(t.count(x) for x in ('لاحظ','تأمل','اعتبر','خذ الفرق')) for t in actual[1:]); assert cues<=2,(i,cues)
        records.append({'anchor':s['before'],'ids':pids,'paragraph_count':len(s['paras']),'cue_count':cues})
    assert all(count == 1 for count in sentences.values()), (
        "repeated sentences", [sentence for sentence, count in sentences.items() if count > 1],
    )
    rows=[]
    for tr in root.iter(W+'tr'):
        cells=tr.findall(W+'tc')
        if len(cells)==5: cells=cells[:3]+cells[4:]
        if len(cells)==4:
            vals=[text_of(c) for c in cells]
            if vals and vals[0]==(TITLE if archived else 'إشارة - برهان'): rows.append(vals)
    front=list(data['front_row'])
    if archived: front[0],front[3]=TITLE,published_description(root.find(W+'body'))
    assert rows==[front],rows
    result={'status':'verified','sections':len(records),'front_row_verified':True,'records':records}
    a.report.parent.mkdir(parents=True,exist_ok=True); a.report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8'); print(json.dumps(result,ensure_ascii=False))
if __name__=='__main__': main()
