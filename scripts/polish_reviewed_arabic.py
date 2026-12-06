#!/usr/bin/env python3
"""Final Arabic orthography and citation-parenthesis polish for the reviewed Word.

The pass is deliberately conservative: it changes only plain w:t text, never
field instructions, equations, drawings, bookmarks, section geometry or table
structure. It normalizes unambiguous hamzat-qat' spellings, common functional
diacritics, Arabic punctuation, answer labels, parenthesis spacing and the
placement of an already-existing direct citation before sentence punctuation.
It does not invent citations or alter inferential content.
"""
from pathlib import Path
from zipfile import ZipFile
from copy import copy
from xml.etree import ElementTree as ET
from xml.sax.saxutils import escape, unescape
import json,re,sys,hashlib
from xml.parsers import expat

ROOT=Path(__file__).resolve().parents[1]
DOC='word/document.xml'
PARTS={DOC,'word/footnotes.xml','word/endnotes.xml'}
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
AR=re.compile(r'[\u0600-\u06ff]')
WORDCH=r'[\w\u0600-\u06ff]'

WORDS={
 'اذا':'إذا','الى':'إلى','الا':'إلا','اما':'أما','اذن':'إذن','لان':'لأن',
 'بانه':'بأنه','بانها':'بأنها','بانهم':'بأنهم',
 'انه':'أنه','انها':'أنها','انهم':'أنهم','انهن':'أنهن',
 'اثبات':'إثبات','اثبت':'أثبت','اصل':'أصل','اصلا':'أصلًا','اصول':'أصول','اصلي':'أصلي',
 'اول':'أول','اولا':'أولًا','اخر':'آخر','اخرى':'أخرى','اكثر':'أكثر','اقل':'أقل',
 'اي':'أي','ايضا':'أيضًا','احد':'أحد','اقامة':'إقامة','احالة':'إحالة','احكام':'أحكام',
 'ادراك':'إدراك','ادراكي':'إدراكي','ادراكية':'إدراكية',
 'امكان':'إمكان','امكانية':'إمكانية','ايجاب':'إيجاب','اسناد':'إسناد',
 'اجابة':'إجابة','اشكال':'إشكال','اطلاق':'إطلاق','اعادة':'إعادة','انكار':'إنكار',
 'ايجاد':'إيجاد','اثر':'أثر','اثار':'آثار','ثانيا':'ثانيًا','ثالثا':'ثالثًا',
 'رابعا':'رابعًا','خامسا':'خامسًا','دائما':'دائمًا','مطلقا':'مطلقًا','رتبة':'رُتبة',
 'الاول':'الأول','الاولى':'الأولى','الاخر':'الآخر','الاخرى':'الأخرى',
 'الاصول':'الأصول','الاصل':'الأصل','الاثبات':'الإثبات','الامكان':'الإمكان',
 'الايجاب':'الإيجاب','الاسناد':'الإسناد','الادراك':'الإدراك','الاشكال':'الإشكال',
 'الاحالة':'الإحالة','الاقامة':'الإقامة','الاثر':'الأثر','الاثار':'الآثار',
 'او':'أو','الان':'الآن','اريد':'أريد','اخذ':'أخذ','الاخذ':'الأخذ',
 'الالزام':'الإلزام','الالزامات':'الإلزامات','الاغلاق':'الإغلاق','الاجابة':'الإجابة',
 'الاشياء':'الأشياء','الانماط':'الأنماط','انماط':'أنماط','الاعم':'الأعم','الاحوال':'الأحوال',
 'الارادة':'الإرادة','ارادة':'إرادة','الاله':'الإله','الالهي':'الإلهي','الالهية':'الإلهية',
 'الايجاد':'الإيجاد','الاصالة':'الأصالة','تاسيس':'تأسيس','التاسيس':'التأسيس',
 'تاويل':'تأويل','التاويل':'التأويل','تاخر':'تأخر','التاخر':'التأخر',
 'مبدا':'مبدأ','المبدا':'المبدأ','منشا':'منشأ','المنشا':'المنشأ','خطا':'خطأ','الخطا':'الخطأ',
 'شيئ':'شيء','الشيئ':'الشيء','الماهيه':'الماهية','القضيه':'القضية','الحقيقه':'الحقيقة',
 'الهيولي':'الهيولى','هيولي':'هيولى','الشايع':'الشائع','شايع':'شائع',
 'الاخير':'الأخير','الاخيرة':'الأخيرة','الادنى':'الأدنى','الاعلى':'الأعلى',
 'اليه':'إليه','اليها':'إليها','اليهم':'إليهم'
}
PHRASES=[
 (r'لنفرض ان(?=\s)','لنفرض أن'),(r'نفرض ان(?=\s)','نفرض أن'),
 (r'ثبت ان(?=\s)','ثبت أن'),(r'يثبت ان(?=\s)','يثبت أن'),
 (r'يلزم ان(?=\s)','يلزم أن'),(r'يستلزم ان(?=\s)','يستلزم أن'),
 (r'يعني ان(?=\s)','يعني أن'),(r'يمكن ان(?=\s)','يمكن أن'),
 (r'يجوز ان(?=\s)','يجوز أن'),(r'يمتنع ان(?=\s)','يمتنع أن'),
 (r'يجب ان(?=\s)','يجب أن'),(r'يصح ان(?=\s)','يصح أن'),
 (r'مع ان(?=\s)','مع أن'),(r'دون ان(?=\s)','دون أن'),
 (r'قبل ان(?=\s)','قبل أن'),(r'بعد ان(?=\s)','بعد أن'),
 (r'على ان(?=\s)','على أن'),(r'غير ان(?=\s)','غير أن'),
 (r'بما ان(?=\s)','بما أن'),(r'من ان(?=\s)','من أن'),
 (r'(?<![\w\u0600-\u06ff])ان كان(?![\w\u0600-\u06ff])','إن كان'),
 (r'(?<![\w\u0600-\u06ff])ان لم(?![\w\u0600-\u06ff])','إن لم'),
 (r'(?<![\w\u0600-\u06ff])ان ثبت(?![\w\u0600-\u06ff])','إن ثبت'),
 (r'(?<![\w\u0600-\u06ff])ان قيل(?![\w\u0600-\u06ff])','إن قيل'),
 (r'(?<![\w\u0600-\u06ff])ان أريد(?![\w\u0600-\u06ff])','إن أريد'),
]
CITE_START=r'(?:بالاستناد|استنادا|الخطوة|الخطوات|الخطوتين|ت[0-9٠-٩]|م[0-9٠-٩]|القضية|الوصل|قبلي|نتيجة|فرض|حصر|تعريف|المبرهنة|المسلمة)'
BAD_WORDS=tuple(WORDS)

def word_replace(s,a,b):
    return re.sub(r'(?<![\w\u0600-\u06ff])'+re.escape(a)+r'(?![\w\u0600-\u06ff])',b,s)

def polish_text(s):
    if not s or not AR.search(s):
        return s
    for a,b in WORDS.items():
        s=word_replace(s,a,b)
    for a,b in PHRASES:
        s=re.sub(a,b,s)
    # Frequent conjunctional particles in this manuscript.
    s=re.sub(r'(?<![\\w\\u0600-\\u06ff])فان(?=\\s)', 'فإن', s)
    s=re.sub(r'(?<![\\w\\u0600-\\u06ff])وان(?=\\s)', 'وإن', s)
    s=re.sub(r'(?<![\\w\\u0600-\\u06ff])ان(?=\\s+(?:كان|كانت|لم|قيل|ثبت|أريد|اريد|وجد|وجدت|صح|صحح|بطل|بطلت|تعذر|تعين|ظهر|حصل|وقع|فرض))', 'إن', s)
    # Repair logically reversed Arabic evidential parentheses only when their
    # content carries an unmistakable proof/citation cue.
    cue=r'(?:بالاستناد|استنادا|وهذا|هذا هو|حصر|فرض|المسلمة|القضية|الوصل|التعريف|الخطوة|الخطوات|المبرهنة)'
    s=re.sub(r'\\)\\s*('+cue+r'[^()]{0,700})\\(', lambda m:'('+m.group(1).strip()+')', s)
    s=s.replace(',', '،').replace(';','؛')
    s=re.sub(r'\s+([،؛:.؟!])',r'\1',s)
    s=re.sub(r'([،؛:؟!])(?=[\u0600-\u06ff0-9٠-٩])',r'\1 ',s)
    s=re.sub(r'\(\s+', '(', s)
    s=re.sub(r'\s+\)', ')', s)
    # An evidential parenthesis belongs to the proposition immediately before it.
    # Move only punctuation that already separates the proposition from its citation.
    pat=r'([.،؛])\s*(\('+CITE_START+r'[^)]*\))'
    s=re.sub(pat,lambda m:' '+m.group(2)+m.group(1),s)
    # Normalize an inline author answer boundary in one idempotent rule.
    # Existing sentence punctuation plus the answer label is collapsed to exactly
    # one full stop and one label; an answer label at paragraph start is preserved.
    s=re.sub(r'(?:[،؛,:.؟!]\s*|\s+)الجواب\s*[.:]?\s*', '. الجواب: ', s)
    s=re.sub(r'(^|[.؟!؛:]\s+)اذن(?=\s)',r'\1إذن،',s)
    s=re.sub(r'[ \t]{2,}',' ',s)
    return s

def meta(raw):
    root=ET.fromstring(raw)
    out={}
    for p in root.iter(W+'p'):
        pid=p.get(W14+'paraId')
        if not pid:
            continue
        st=p.find(W+'pPr/'+W+'pStyle')
        style=st.get(W+'val','') if st is not None else ''
        text=''.join(t.text or '' for t in p.iter(W+'t'))
        protected=(p.find('.//'+W+'fldChar') is not None or
                   p.find('.//'+W+'instrText') is not None or
                   p.find('.//'+M+'oMath') is not None or
                   p.find('.//'+W+'drawing') is not None or
                   p.find('.//'+W+'pict') is not None)
        out[pid]=(style,text,protected)
    return out

def spans(raw,selected):
    """Return byte spans of every w:t belonging to selected paragraph IDs.

    This parser is intentionally independent of the source-manuscript paragraph
    parser: reviewed Word can contain hyperlinks, bookmarks, content controls
    and other nested run containers, so the closing w:p need not be the next
    byte token at the expat paragraph-end callback.
    """
    parser=expat.ParserCreate(namespace_separator=' ')
    pstack=[]
    tstack=[]
    out={pid:[] for pid in selected}
    def start(tag,attrs):
        if tag=='http://schemas.openxmlformats.org/wordprocessingml/2006/main p':
            pstack.append(attrs.get('http://schemas.microsoft.com/office/word/2010/wordml paraId'))
            return
        if tag=='http://schemas.openxmlformats.org/wordprocessingml/2006/main t' and pstack:
            pid=pstack[-1]
            if pid in out:
                at=parser.CurrentByteIndex
                begin=raw.index(b'>',at)+1
                tstack.append((pid,begin))
            else:
                tstack.append((None,None))
    def end(tag):
        if tag=='http://schemas.openxmlformats.org/wordprocessingml/2006/main t':
            pid,begin=tstack.pop()
            if pid is not None:
                out[pid].append((begin,parser.CurrentByteIndex))
            return
        if tag=='http://schemas.openxmlformats.org/wordprocessingml/2006/main p':
            pstack.pop()
    parser.StartElementHandler=start
    parser.EndElementHandler=end
    parser.Parse(raw,True)
    return {pid:runs for pid,runs in out.items() if runs}

def vals(raw,runs):
    return [unescape(raw[a:b].decode('utf-8')) for a,b in runs]

def prose_terminal(style,text):
    t=text.strip()
    if not t or not AR.search(t):
        return False
    if style.lower().startswith(('heading','toc','title')):
        return False
    if re.fullmatch(r'(?:البرهان|برهان|التعريفات|تعريفات|المسلمات|مسلمات|الاعتراضات|ملحق الاعتراضات|تنبيه|تنبيهات)[:：]?',t):
        return False
    if re.match(r'^(?:المبرهنة|مبرهنة|البرهان|القسم|المطلب|المطلوب|ملحق|تنبيه|تنبيهات|اعتراضات|الاعتراضات|تعريفات|التعريفات)\\b',t):
        return False
    if len(t)<24:
        return False
    if t.endswith(('.', '؟','!','؛',':','،')):
        return False
    if re.match(r'^(?:الوصل|القضية|قبلي|الفصل|الإلزام|الالزام)\b',t) and len(t)<120:
        return False
    return True

def transform(raw,report):
    md=meta(raw)
    ps=spans(raw,set(md))
    changes=[]
    for pid,runs in ps.items():
        style,whole,protected=md[pid]
        if protected or pid.startswith(('700B50','700C60','700C61')):
            report['protected']+=1
            continue
        oldvals=vals(raw,runs)
        newvals=[polish_text(x) for x in oldvals]
        joined=''.join(newvals)
        if prose_terminal(style,joined):
            nz=[i for i,x in enumerate(newvals) if x]
            if nz:
                newvals[nz[-1]]=newvals[nz[-1]].rstrip()+'.'
                joined=''.join(newvals)
        if oldvals!=newvals:
            report['changed_paragraphs']+=1
            report['changed_ids'].append(pid)
            for (a,b),old,new in zip(runs,oldvals,newvals):
                if old!=new:
                    changes.append((a,b,escape(new).encode('utf-8')))
        # Residual mechanical issues after the intended transformation.
        for bad in BAD_WORDS:
            if re.search(r'(?<![\w\u0600-\u06ff])'+re.escape(bad)+r'(?![\w\u0600-\u06ff])',joined):
                report['residual_words'].append({'para_id':pid,'word':bad,'text':joined})
                break
        if re.search(r'[.،؛]\s*\('+CITE_START+r'[^)]*\)',joined):
            report['misplaced_citations'].append({'para_id':pid,'text':joined})
        balance_text=re.sub(r'^\\s*[0-9٠-٩]+\\)\\s*','',joined)
        depth=0;bad_balance=False
        for c in balance_text:
            if c=='(': depth+=1
            elif c==')':
                depth-=1
                if depth<0: bad_balance=True;break
        if depth or bad_balance:
            report['unbalanced_parentheses'].append({'para_id':pid,'text':joined})
    out=raw;end=0;parts=[]
    for a,b,new in sorted(changes):
        assert a>=end
        parts.extend((raw[end:a],new));end=b
    out=b''.join([*parts,raw[end:]])
    ET.fromstring(out)
    assert len(meta(out))==len(md)
    return out

def patch(path,report_path=None):
    path=Path(path)
    assert path.name!='r2.docx'
    tmp=path.with_name(path.name+'.arabic-polish-tmp')
    reports={}
    try:
        with ZipFile(path) as zin,ZipFile(tmp,'w') as zout:
            zout.comment=zin.comment
            for item in zin.infolist():
                raw=zin.read(item.filename)
                if item.filename in PARTS:
                    rep={'changed_paragraphs':0,'changed_ids':[],'protected':0,
                         'residual_words':[],'misplaced_citations':[],'unbalanced_parentheses':[]}
                    new=transform(raw,rep)
                    # Idempotence is mandatory.
                    again={'changed_paragraphs':0,'changed_ids':[],'protected':0,
                           'residual_words':[],'misplaced_citations':[],'unbalanced_parentheses':[]}
                    second=transform(new,again)
                    if second!=new:
                        rep['second_pass_changed_ids']=again['changed_ids']
                        print('NON_IDEMPOTENT',item.filename,again['changed_ids'][:200])
                        raise AssertionError((item.filename,'second-pass changes',again['changed_ids'][:200]))
                    reports[item.filename]=rep
                else:
                    new=raw
                zout.writestr(copy(item),new)
        with ZipFile(path) as a,ZipFile(tmp) as b:
            assert b.testzip() is None and a.namelist()==b.namelist()
            assert all(a.read(n)==b.read(n) for n in a.namelist() if n not in PARTS)
        tmp.replace(path)
        if report_path is None:
            report_path=ROOT/'review/full-book-language-polish-verification.json'
        Path(report_path).write_text(json.dumps(reports,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
        total=sum(x['changed_paragraphs'] for x in reports.values())
        residual=sum(len(x['residual_words']) for x in reports.values())
        misplaced=sum(len(x['misplaced_citations']) for x in reports.values())
        unbalanced=sum(len(x['unbalanced_parentheses']) for x in reports.values())
        print('Arabic prose polish changed paragraphs:',total)
        print('Residual safe-word defects:',residual,'misplaced existing citations:',misplaced,'unbalanced parentheses:',unbalanced)
        assert residual==0
        assert misplaced==0
        assert unbalanced==0
    finally:
        tmp.unlink(missing_ok=True)

if __name__=='__main__':
    target=Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/'edits/r2-reviewed.docx'
    report=Path(sys.argv[2]) if len(sys.argv)>2 else None
    patch(target,report)
