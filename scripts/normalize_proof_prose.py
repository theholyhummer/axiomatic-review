"""Normalize proof-body text without changing the original Word structure."""
import re
from xml.parsers import expat

WORD = 'http://schemas.openxmlformats.org/wordprocessingml/2006/main '
PARA_ID = 'http://schemas.microsoft.com/office/word/2010/wordml paraId'
D = r'[0-9٠-٩۰-۹]'
NUMBERED = re.compile(r'^\s*(?:'+D+r'+(?:\s+|[.)\-–]\s+)|[مت]\s*[*＊]?\s*'+D+r'+(?:[*＊أ-ي])?(?=\s|[:：.]))')
BLOCK = re.compile(r'^(?:المسل[ّ]?مات|مسلمات|التعريفات|تعريفات|ما ثبت سابق[اًًا]*)(?:\s*[:：.]|\s*$)')
BREAK = re.compile(r'^(?:البرهان|برهان|القضية|قضية|الوصل|المبرهنة|الفصل|القسم|الفرع|الملحق|ملحق|اعتراض|الاعتراضات|تنبيه|تنبيهات|ملحوظة|ملحوظات|إشارة|النتيجة|نتيجة|تمهيد)(?:\s|[:：.]|$)')
BOLD = re.compile(rb'<w:(?:b|bCs)(?=[\s/>])[^>]*/>')
PROPS = re.compile(rb'<w:rPr(?:\s[^>]*)?>.*?</w:rPr>|<w:rPr(?:\s[^>]*)?/>', re.S)
HEAD = re.compile(rb'<w:r(?=[\s>])[^>]*>')
PREFIX = re.compile(rb'(?:<w:(?:rStyle|rFonts)(?=[\s/>])[^>]*/>)*')
OFF = b'<w:b w:val="0"/><w:bCs w:val="0"/>'

def regular_run(run):
    match = HEAD.match(run)
    assert match
    prop = PROPS.match(run, match.end())
    if prop is None:
        return run[:match.end()] + b'<w:rPr>'+OFF+b'</w:rPr>' + run[match.end():]
    old = prop.group()
    if b'<w:rPrChange' in old:
        return run
    if old.endswith(b'/>') and b'</w:rPr>' not in old:
        new = old[:-2] + b'>'+OFF+b'</w:rPr>'
    else:
        start = old.index(b'>')+1
        inside = BOLD.sub(b'', old[start:-len(b'</w:rPr>')])
        pos = PREFIX.match(inside).end()
        new = old[:start]+inside[:pos]+OFF+inside[pos:]+b'</w:rPr>'
    return run[:prop.start()] + new + run[prop.end():]

def normalize_proof_prose(xml):
    parser = expat.ParserCreate(namespace_separator=' ')
    stack, paras, run_stack, records = [], [], [], []
    ordinal = 0
    def start(tag, attr):
        nonlocal ordinal
        offset = parser.CurrentByteIndex
        parent = stack[-1][0] if stack else ''
        stack.append((tag, offset))
        if tag == WORD+'p':
            ordinal += 1
            paras.append({'ordinal':ordinal,'id':attr.get(PARA_ID),'text':[],
                'runs':[],'style':'','outline':False,'body':parent == WORD+'body'})
        if not paras:
            return
        para = paras[-1]
        if tag == WORD+'pStyle' and parent == WORD+'pPr':
            para['style'] = attr.get(WORD+'val','')
        if tag == WORD+'outlineLvl' and parent == WORD+'pPr':
            para['outline'] = True
        if tag == WORD+'r':
            run_stack.append({'para':para,'start':offset,'text':False,
                'direct':parent == WORD+'p'})
    def chars(value):
        if not paras or not stack or stack[-1][0] != WORD+'t':
            return
        paras[-1]['text'].append(value)
        if run_stack and run_stack[-1]['para'] is paras[-1] and value.strip():
            run_stack[-1]['text'] = True
    def end(tag):
        stack.pop()
        if tag == WORD+'r' and run_stack:
            run = run_stack.pop()
            if run['text'] and run['direct']:
                stop = parser.CurrentByteIndex
                assert xml.startswith(b'</w:r>',stop)
                run['para']['runs'].append((run['start'],stop+len(b'</w:r>')))
        if tag == WORD+'p':
            records.append(paras.pop())
    parser.StartElementHandler=start
    parser.EndElementHandler=end
    parser.CharacterDataHandler=chars
    parser.Parse(xml,True)
    in_block=False
    edits=[]
    inserted_title_count = 0
    for para in sorted(records,key=lambda x:x['ordinal']):
        if re.fullmatch(r'700B50[0-9A-F]{2}', para['id'] or ''):
            inserted_title_count += 1
            continue
        if not para['body'] or para['ordinal']-inserted_title_count<374:
            continue
        text=''.join(para['text']).strip()
        if not text:
            continue
        style=para['style'].casefold()
        heading=para['outline'] or bool(re.search(r'heading|title|toc|عنوان',style))
        if BLOCK.match(text):
            in_block=True
            continue
        if BREAK.match(text) or heading:
            in_block=False
            if heading or not NUMBERED.match(text):
                continue
        if not (NUMBERED.match(text) or in_block):
            continue
        for start,stop in para['runs']:
            old=xml[start:stop]
            new=regular_run(old)
            if old!=new:
                edits.append((start,stop,new))
    end=0
    pieces=[]
    for start,stop,new in sorted(edits):
        assert start>=end
        pieces.extend((xml[end:start],new))
        end=stop
    pieces.append(xml[end:])
    return b''.join(pieces)
