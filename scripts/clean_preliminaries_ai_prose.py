#!/usr/bin/env python3
from __future__ import annotations
import argparse,hashlib,json,re
from pathlib import Path
from zipfile import ZipFile,ZIP_DEFLATED
from lxml import etree as E
ROOT=Path(__file__).resolve().parents[1]
DATA=ROOT/'review/preliminaries-prose-rewrite.json'
ORDERED=ROOT/'review/qabli-one-ordered-native-review.json'
# These two previously published B53 rows carry a literal forbidden by this
# intermediate cleaner. Their exact authored arrays are restored by the later
# ordered native overlay; no other anchor or variant is eligible for reversal.
ORDERED_EARLY_REPLAY=('470EAA8D','3D5CE0B5')
DOC='word/document.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
FORMS=[
 (re.compile(r'بعينهما\\b'),'نفسيهما'),
 (re.compile(r'بعينها\\b'),'نفسها'),
 (re.compile(r'بعينه\\b'),'نفسه'),
 (re.compile(r'بعين\\b'),'بنفس'),
 (re.compile(r'لعين\\b'),'لنفس'),
 (re.compile(r'(?<![\\u0621-\\u064A])عينها\\b'),'نفسها'),
 (re.compile(r'(?<![\\u0621-\\u064A])عينه\\b'),'نفسه'),
 (re.compile(r'(?<![\\u0621-\\u064A])عين\\b'),'نفس'),
]
def text_of(p): return ''.join(t.text or '' for t in p.iter(W+'t')).strip()
def set_text(p,new):
    ts=list(p.iter(W+'t'))
    assert ts,'paragraph has no text run'
    ts[0].text=new
    for t in ts[1:]: t.text=''
def restore_ordered_early_inputs(ps, by, pos, lo, hi, replacements):
    reviewed=json.loads(ORDERED.read_text(encoding='utf-8'))['paragraphs']
    restored=[]
    for pid in ORDERED_EARLY_REPLAY:
        assert pid in by and pid in reviewed and pid not in replacements,pid
        p=by[pid]
        assert lo<=pos[id(p)]<hi,pid
        assert sum(q.get(W14+'paraId')==pid for q in ps)==1,pid
        nodes=list(p.iter(W+'t'))
        pair=reviewed[pid]
        before,after=pair['before'],pair['after']
        assert len(nodes)==len(before)==len(after) and before!=after,pid
        assert 'يمس' not in ''.join(before) and 'يمس' in ''.join(after),pid
        actual=[t.text or '' for t in nodes]
        assert actual in (before,after),(pid,'unrecognized native text variant',actual)
        if actual==after:
            for node,old,current in zip(nodes,before,actual,strict=True):
                if old!=current:
                    assert old and current,pid
                    node.text=old
            restored.append(pid)
    return restored
def patch(inp,out,report):
    data=json.loads(DATA.read_text(encoding='utf-8'))
    with ZipFile(inp) as z:
        root=E.fromstring(z.read(DOC),E.XMLParser(remove_blank_text=False,huge_tree=True))
        ps=list(root.iter(W+'p')); by={p.get(W14+'paraId'):p for p in ps if p.get(W14+'paraId')}
        assert data['start_para_id'] in by and data['end_para_id'] in by
        pos={id(p):i for i,p in enumerate(ps)}
        lo=pos[id(by[data['start_para_id']])]; hi=pos[id(by[data['end_para_id']])]
        restored=restore_ordered_early_inputs(ps,by,pos,lo,hi,data['replacements'])
        rewritten=[]
        for pid,new in data['replacements'].items():
            assert pid in by,pid
            assert lo<=pos[id(by[pid])]<hi,pid
            old=text_of(by[pid])
            set_text(by[pid],new)
            rewritten.append({'para_id':pid,'before':old,'after':new})
        same_meaning=0
        for p in ps[lo:hi]:
            for t in p.iter(W+'t'):
                s=t.text or ''; n=s
                for rg,rp in FORMS: n=rg.sub(rp,n)
                if n!=s:
                    same_meaning+=1
                    t.text=n
        prelim='\n'.join(text_of(p) for p in ps[lo:hi])
        for bad in ('يمس','ومن هذه الجهة','وبحسب هذا الاعتبار','ومن هنا يتضح'):
            assert bad not in prelim,bad
        assert not re.search(r'(?<![\\u0621-\\u064A])عين(?=\\s)',prelim)
        assert not re.search(r'\\bبعينه\\b|\\bبعينها\\b|\\bبعينهما\\b',prelim)
        # Authorial anti-rhythm gate: targeted prose must not collapse into
        # serial comma/semicolon clauses with the same waw-led cadence.
        for pid in data['replacements']:
            txt=text_of(by[pid])
            for sentence in re.split(r'[.!؟]',txt):
                parts=re.split(r'[،؛]',sentence)[1:]
                waw=sum(1 for part in parts if part.strip().startswith('و'))
                assert waw<=2,(pid,'stacked rhythmic coordination',sentence)
        xml=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
        out.parent.mkdir(parents=True,exist_ok=True)
        with ZipFile(out,'w',ZIP_DEFLATED) as w:
            for info in z.infolist(): w.writestr(info,xml if info.filename==DOC else z.read(info.filename))
    with ZipFile(out) as z: assert z.testzip() is None
    result={'status':'verified','rewritten_paragraphs':len(rewritten),'restored_ordered_early_inputs':restored,'same_meaning_ain_nodes_rewritten':same_meaning,'sha256':hashlib.sha256(out.read_bytes()).hexdigest()}
    report.parent.mkdir(parents=True,exist_ok=True); report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(result,ensure_ascii=False))
def main():
    ap=argparse.ArgumentParser(); ap.add_argument('input',type=Path); ap.add_argument('output',type=Path); ap.add_argument('--report',type=Path,required=True); a=ap.parse_args()
    patch(a.input,a.output,a.report)
if __name__=='__main__': main()
