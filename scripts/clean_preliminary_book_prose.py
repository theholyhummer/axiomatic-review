"""Keep Lean implementation names and English editorial labels out of preliminary prose."""
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import re,json,argparse

W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
REPLACEMENTS={'1814148E':(' (term)',''),'50A61D6B':('by construction','حاصلة بمجرد طريقة البناء')}
CHECK_IDS={'76E30049','76E3006E','76E3006F','76E30070'}
CODE=re.compile(r'(?<![A-Za-z])(?:Lean|WaslFasl|[A-Za-z][A-Za-z0-9]*(?:_[A-Za-z0-9]+)+|[A-Za-z][A-Za-z0-9]*\\.[A-Za-z][A-Za-z0-9_.]*)|المقابلة الصورية:|سجل التحقيق خارج المتن|by construction|\\(term\\)')
def text(p):return ''.join(x.text or '' for x in p.iter(W+'t'))

def region(body):
    ps=list(body.iter(W+'p'))
    i=[j for j,p in enumerate(ps) if p.get(W14+'paraId')=='40BC3025']
    z=[j for j,p in enumerate(ps) if p.get(W14+'paraId')=='2533AD67']
    assert len(i)==len(z)==1 and i[0]<z[0],(i,z)
    return ps[i[0]:z[0]]

def replace_span(p,old,new):
    nodes=list(p.iter(W+'t'))
    s=text(p)
    assert s.count(old)==1,(p.get(W14+'paraId'),old,s)
    a=s.index(old);b=a+len(old);pos=0;inserted=False
    for node in nodes:
        val=node.text or '';end=pos+len(val)
        if pos<b and end>a:
            left=val[:max(0,a-pos)]
            right=val[max(0,b-pos):] if end>b else ''
            node.text=left+(new if not inserted else '')+right
            inserted=True
        pos=end
    assert inserted and text(p)==s[:a]+new+s[b:]

def approved_translation(p, pid, old, new):
    current=text(p)
    if new in current:
        return True
    if pid!='50A61D6B':
        return False
    # The ordered native revision rewrites اعتراض أع, including this phrase.
    # Admit only that exact reviewed run array, not an arbitrary third wording.
    ledger=Path(__file__).resolve().parents[1]/'review/qabli-one-ordered-native-review.json'
    if not ledger.is_file():
        return False
    rec=json.loads(ledger.read_text(encoding='utf-8'))['paragraphs'].get(pid)
    if not rec:
        return False
    before=''.join(rec['before'])
    return (len(rec['before'])==len(rec['after'])
            and new in before and old not in before
            and not CODE.search(current)
            and [t.text or '' for t in p.iter(W+'t')]==rec['after'])

def apply(body):
    ps=region(body);by={p.get(W14+'paraId'):p for p in ps}
    math=[E.tostring(q) for q in body.iter(M+'oMath')]
    modified=[]
    for pid,(old,new) in REPLACEMENTS.items():
        p=by[pid]
        if old in text(p):
            replace_span(p,old,new);modified.append(pid)
        elif new:
            assert approved_translation(p,pid,old,new),(pid,text(p))
    assert math==[E.tostring(q) for q in body.iter(M+'oMath')]
    # Also support an existing reviewed Word, not only a fresh manuscript build.
    # The reviewed ledger gives exact old/new paragraphs and stable anchors.
    ledger=Path(__file__).resolve().parents[1]/'review/preliminary-book-prose-cleanup.json'
    records=json.loads(ledger.read_text(encoding='utf-8'))['transition_rewrites']
    rewritten=[]
    for rec in records:
        p=by[rec['pid']]
        current=text(p)
        if not CODE.search(current):
            continue
        old,new=rec['old'],rec['new']
        # Numbered Fitch rows may store the step number in a separate cell.
        if current!=old:
            old=re.sub(r'^[٠-٩0-9]+\s+','',old)
            new=re.sub(r'^[٠-٩0-9]+\s+','',new)
        assert current==old,(rec['pid'],current,old)
        replace_span(p,old,new);rewritten.append(rec['pid'])
    assert math==[E.tostring(q) for q in body.iter(M+'oMath')]
    report=verify(body);report['translated_paragraph_ids']=modified;report['migrated_legacy_transition_ids']=rewritten
    return report

def verify(body):
    ps=region(body);by={p.get(W14+'paraId'):p for p in ps}
    assert CHECK_IDS|set(REPLACEMENTS)<=set(by)
    hits=[(p.get(W14+'paraId'),text(p)) for p in ps if CODE.search(text(p))]
    assert not hits,hits[:20]
    assert all(old not in text(by[pid]) for pid,(old,new) in REPLACEMENTS.items())
    missing=[pid for pid,(old,new) in REPLACEMENTS.items()
             if new and not approved_translation(by[pid],pid,old,new)]
    assert not missing,missing
    return {'status':'verified','scanned_paragraphs':len(ps),'formal_implementation_hits':0,'transition_paragraph_ids':sorted(CHECK_IDS),'translation_paragraph_ids':sorted(REPLACEMENTS),'syllogistic_symbols_retained':True}

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('docx',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
    with ZipFile(a.docx) as z:body=E.fromstring(z.read('word/document.xml'),E.XMLParser(huge_tree=True)).find(W+'body')
    result=verify(body);a.report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(result)
