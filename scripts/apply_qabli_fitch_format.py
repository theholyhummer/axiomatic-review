#!/usr/bin/env python3
from __future__ import annotations
from copy import copy, deepcopy
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as ET
import argparse, json, re, hashlib, os, tempfile

W='http://schemas.openxmlformats.org/wordprocessingml/2006/main'
M='http://schemas.openxmlformats.org/officeDocument/2006/math'
W14='http://schemas.microsoft.com/office/word/2010/wordml'
XML='http://www.w3.org/XML/1998/namespace'
NS={'w':W,'m':M,'w14':W14}
q=lambda ns,t:'{'+ns+'}'+t
qw=lambda t:q(W,t)

START_PID='18849105'   # document:00374
END_PID='6BD3321C'     # document:02952
FONT='Traditional Arabic'
SAMPLE_AFTER_PID='0B2E6C93'
SAMPLE_IDS={
    'title':'6F17C001','explain1':'6F17C002','explain2':'6F17C003',
    'r1':'6F17C011','r2':'6F17C012','r3':'6F17C013',
    'r4':'6F17C014','r5':'6F17C015','r6':'6F17C016',
}

ARABIC_DIGITS=str.maketrans('٠١٢٣٤٥٦٧٨٩۰۱۲۳۴۵۶۷۸۹','01234567890123456789')
ARABIC_ALEF=str.maketrans({'إ':'ا','أ':'ا','آ':'ا','ٱ':'ا'})

MANUAL={
    '033A001B': [(4,6)],
    '1DC481AC': [(1,7)],
    '7A25E8C0': [(2,7)],
    '59601801': [(1,13),(2,13),(4,7)],
    '6FD42331': [(1,7)],
    '1E3D3324': [(3,19),(6,14)],
    '7510B990': [(1,7)],
    '632C4026': [(2,7)],
    '791B3BEB': [(1,10)],
    '1A26E59C': [(1,6)],
    '6635F017': [(1,6)],
    '013C0899': [
        (1,134),(3,11),(5,9),(11,25),(13,20),(23,25),
        (25,60),(27,41),(31,39),(33,35),(35,39),(41,60),(44,50),(52,60),(55,57),(57,60),
        (60,74),(62,64),(64,67),(67,73),
        (78,81),(85,92),
        (94,104),(96,100),(102,104),
        (104,118),(106,108),(108,112),(112,114),(114,118),
        (118,126),(119,125),(121,123),
        (126,134),(128,130),(130,134),
    ],
}

def norm(s:str)->str:
    return s.normalize('NFKC') if False else s.translate(ARABIC_DIGITS).translate(ARABIC_ALEF)

def text_of(p):
    out=[]
    for e in p.iter():
        if e.tag in (qw('t'),q(M,'t')):
            out.append(e.text or '')
    return ''.join(out)

def pid(p):
    return p.get(q(W14,'paraId'))

def step_parts(s):
    m=re.match(r'^(\s*[0-9٠-٩۰-۹]+[.)،:]?\s+)(.*)$',s,re.S)
    if not m:return None
    return m.group(1),m.group(2)

def step_num(s):
    x=step_parts(s)
    if not x:return None
    m=re.search(r'[0-9٠-٩۰-۹]+',x[0])
    return int(m.group().translate(ARABIC_DIGITS))

def body_text(s):
    x=step_parts(s)
    return x[1] if x else s

def is_partition(s):
    t=norm(body_text(s)).strip()
    return bool(re.match(r'^(?:اما|فاما|واما)\b',t) or 'حصر' in t or 'قسمة' in t or 'تقسيم' in t)

def references(s):
    t=norm(s)
    z=set()
    for m in re.finditer(r'الخطو(?:ة|تين|ات)\s+([0-9]+(?:\s*(?:،|,|و|الى|إلى|–|-)\s*[0-9]+)*)',t):
        vals=[int(x) for x in re.findall(r'\d+',m.group(1))]
        z.update(vals)
    for m in re.finditer(r'(?:فرض|نفي|سلب)\s+(?:في\s+)?(?:الخطوة\s+)?([0-9]+)',t):
        z.add(int(m.group(1)))
    return sorted(z)

def explicit_assumption_kind(s, prev_partition=None):
    t=norm(body_text(s)).strip()
    full=norm(s)
    strong_terms=('فرض الخلف','فرض اختبار','فرض الشق','فرض تحقق','فرض اختلال',
                  'فرض مادة','فرض الفرع','فرض السلب','فرض النفي','فرض عدم','فرض مضاف')
    if any(x in full for x in strong_terms) or 'هذا هو فرض' in full:
        return 'strong'
    if re.match(r'^(?:و?ل?نفرض|و?ل?نفترض|فلنفرض|فلنفترض|افترض|افرض)\b',t):
        if re.search(r'\b(?:القسم|الشق|الاول|الثاني|الأول|الثاني)\b',t):
            return 'branch'
        if prev_partition is not None and prev_partition in references(s):
            return 'branch'
    if re.search(r'\(\s*فرض(?:،|\s)',full):
        return 'local'
    return None

def close_targets(s):
    t=norm(body_text(s))
    if not re.search(r'(?:يرد|ترد|يسقط|سقط|يبطل|بطل|يطوى|تطوى|ينتفي|انتفى|يمتنع|رد)\s+[^.،؛]{0,45}(?:فرض|نفي|سلب)|(?:فرض|نفي|سلب)\s+[^.،؛]{0,35}(?:يرد|يسقط|يبطل|يطوى)',t):
        return [],False
    nums=[]
    for m in re.finditer(r'(?:فرض|نفي|سلب)\s+(?:في\s+)?(?:الخطوة\s+)?([0-9]+)',t):
        nums.append(int(m.group(1)))
    return nums,True

def contradiction(s):
    t=norm(body_text(s))
    return bool(re.search(r'تناقض|محال|يخالف|يجتمع[^.]{0,80}(?:نقيض|سلب|رفع)|يثبت[^.]{0,80}و(?:ي|ت)?سلب',t))

def conclusionish(s):
    t=norm(body_text(s)).strip()
    return bool(re.match(r'^(?:ف|و)?(?:ثبت|يثبت|فيثبت|فثبت|اذن|إذن|ينتج|فيتعين|فتعين|حصل|فتحصل|فكل)\b',t) or 'نتيجة' in t)

def branch_parent(lines, i):
    refs=references(lines[i]['text'])
    parts=[x['n'] for x in lines[:i] if x['partition']]
    for r in reversed(refs):
        if r in parts:return r
    for p in reversed(parts):
        if lines[i]['n']-p<=3:return p
    return None

def infer_scopes(lines, group_pid):
    if group_pid in MANUAL:
        return [tuple(x) for x in MANUAL[group_pid]], {'method':'manual','candidates':[]}
    byn={x['n']:x for x in lines}
    candidates=[]
    last_partition=None
    for i,x in enumerate(lines):
        if x['partition']:last_partition=x['n']
        kind=explicit_assumption_kind(x['text'],last_partition)
        if kind:
            candidates.append({'n':x['n'],'kind':kind,'parent':branch_parent(lines,i)})
    candnums={x['n'] for x in candidates}
    intervals=[]
    closed=set()

    # explicit discharge lines
    for i,x in enumerate(lines):
        nums,isclose=close_targets(x['text'])
        if not isclose:continue
        targets=[n for n in nums if n in candnums and n<x['n'] and n not in closed]
        if not targets:
            # prior contradiction may explicitly cite the assumption
            if i>0 and contradiction(lines[i-1]['text']):
                refs=set(references(lines[i-1]['text']))
                targets=[c['n'] for c in candidates if c['n'] in refs and c['n']<x['n'] and c['n'] not in closed]
        if not targets:
            # generic "يرد الفرض": nearest open strong/branch/local candidate
            open_c=[c for c in candidates if c['n']<x['n'] and c['n'] not in closed]
            if open_c:
                strong=[c for c in open_c if c['kind']=='strong']
                targets=[(strong or open_c)[-1]['n']]
        for n in targets:
            intervals.append((n,x['n']))
            closed.add(n)

    # sibling case assumptions under same explicit partition
    siblings={}
    for c in candidates:
        if c['kind']=='branch' and c['parent'] is not None:
            siblings.setdefault(c['parent'],[]).append(c)
    for parent,ss in siblings.items():
        ss=sorted(ss,key=lambda x:x['n'])
        for a,b in zip(ss,ss[1:]):
            if a['n'] not in closed:
                intervals.append((a['n'],b['n']))
                closed.add(a['n'])
        if ss and ss[-1]['n'] not in closed:
            a=ss[-1]['n']
            # stop before the next independent temporary assumption or at group end+1
            later=[c['n'] for c in candidates if c['n']>a and c['parent']!=parent]
            end=min(later) if later else lines[-1]['n']+1
            # if the final line is a synthesis/conclusion, keep it outside
            if end==lines[-1]['n']+1 and conclusionish(lines[-1]['text']) and lines[-1]['n']>a:
                end=lines[-1]['n']
            if end>a:
                intervals.append((a,end));closed.add(a)

    # strong assumptions with a contradiction followed by a conclusion/discharge
    for c in candidates:
        if c['n'] in closed or c['kind']!='strong':continue
        a=c['n']
        for j,x in enumerate(lines):
            if x['n']<=a:continue
            if contradiction(x['text']):
                refs=set(references(x['text']))
                if a in refs or not refs:
                    if j+1<len(lines) and conclusionish(lines[j+1]['text']):
                        intervals.append((a,lines[j+1]['n']));closed.add(a);break
        # Unresolved strong assumptions stay visually unscoped unless their
        # discharge is explicit or has been manually read above.  A terminal
        # conclusion alone is not enough to guess a Fitch boundary.
        if a in closed:continue

    # local assumptions are only drawn if an explicit discharge matched them.
    intervals=sorted(set(intervals),key=lambda z:(z[0],-z[1]))
    # reject malformed and crossing scopes; retain higher confidence/longer outer interval.
    good=[]
    for a,b in intervals:
        if b<=a or a not in byn:continue
        crossing=False
        for c,d in good:
            if (c<a<d<b) or (a<c<b<d):
                crossing=True;break
        if not crossing:good.append((a,b))
    return good, {'method':'inferred','candidates':candidates,'closed':sorted(closed)}

def elem(parent,tag,**attrs):
    x=ET.SubElement(parent,qw(tag))
    for k,v in attrs.items():x.set(qw(k),str(v))
    return x

def set_border(tc, side, val='single', sz='8', color='000000'):
    pr=tc.find(qw('tcPr'))
    if pr is None:pr=ET.SubElement(tc,qw('tcPr'))
    bs=pr.find(qw('tcBorders'))
    if bs is None:bs=ET.SubElement(pr,qw('tcBorders'))
    old=bs.find(qw(side))
    if old is not None:bs.remove(old)
    z=ET.SubElement(bs,qw(side));z.set(qw('val'),val);z.set(qw('sz'),sz);z.set(qw('color'),color)

def set_cell_width(tc,w):
    pr=tc.find(qw('tcPr'))
    if pr is None:pr=ET.SubElement(tc,qw('tcPr'))
    x=ET.SubElement(pr,qw('tcW'));x.set(qw('w'),str(w));x.set(qw('type'),'dxa')
    v=ET.SubElement(pr,qw('vAlign'));v.set(qw('val'),'top')
    mar=ET.SubElement(pr,qw('tcMar'))
    for side in ('top','bottom','left','right'):
        z=ET.SubElement(mar,qw(side));z.set(qw('w'),'0' if side in ('top','bottom') else '45');z.set(qw('type'),'dxa')

def set_gridspan(tc,n):
    if n<=1:return
    pr=tc.find(qw('tcPr'))
    if pr is None:pr=ET.SubElement(tc,qw('tcPr'))
    x=ET.SubElement(pr,qw('gridSpan'));x.set(qw('val'),str(n))

def ensure_p_format(p, align='right'):
    pr=p.find(qw('pPr'))
    if pr is None:
        pr=ET.Element(qw('pPr'));p.insert(0,pr)
    if pr.find(qw('bidi')) is None:ET.SubElement(pr,qw('bidi'))
    jc=pr.find(qw('jc'))
    if jc is None:jc=ET.SubElement(pr,qw('jc'))
    jc.set(qw('val'),align)
    sp=pr.find(qw('spacing'))
    if sp is None:sp=ET.SubElement(pr,qw('spacing'))
    sp.set(qw('before'),'0');sp.set(qw('after'),'0')
    return pr

def apply_font(p):
    for r in p.iter(qw('r')):
        if not list(r.iter(qw('t'))):continue
        rp=r.find(qw('rPr'))
        if rp is None:
            rp=ET.Element(qw('rPr'));r.insert(0,rp)
        rf=rp.find(qw('rFonts'))
        if rf is None:
            rf=ET.Element(qw('rFonts'));rp.insert(0,rf)
        for k in ('asciiTheme','hAnsiTheme','eastAsiaTheme','cstheme','csTheme'):
            rf.attrib.pop(qw(k),None)
        for k in ('ascii','hAnsi','eastAsia','cs'):rf.set(qw(k),FONT)
        if rp.find(qw('rtl')) is None:ET.SubElement(rp,qw('rtl'))

def strip_prefix(p,prefix):
    remaining=len(prefix)
    for t in p.iter(qw('t')):
        if remaining<=0:break
        s=t.text or ''
        take=min(remaining,len(s))
        expected=prefix[len(prefix)-remaining:len(prefix)-remaining+take]
        if s[:take]!=expected:
            raise ValueError('Step-number prefix is not contiguous in Word text runs')
        t.text=s[take:]
        if t.text.startswith(' ') or t.text.endswith(' '):t.set(q(XML,'space'),'preserve')
        remaining-=take
    if remaining:raise ValueError('Unable to remove complete step prefix')

def new_number_p(prefix, source_p):
    p=ET.Element(qw('p'));ensure_p_format(p,'center')
    r=ET.SubElement(p,qw('r'))
    # copy a size/bold template from the first run, but normalize the typeface
    src=source_p.find('.//w:r',NS)
    if src is not None and src.find(qw('rPr')) is not None:
        r.append(deepcopy(src.find(qw('rPr'))))
    rp=r.find(qw('rPr'))
    if rp is None:rp=ET.SubElement(r,qw('rPr'))
    rf=rp.find(qw('rFonts'))
    if rf is None:rf=ET.SubElement(rp,qw('rFonts'))
    for k in ('ascii','hAnsi','eastAsia','cs'):rf.set(qw(k),FONT)
    if rp.find(qw('rtl')) is None:ET.SubElement(rp,qw('rtl'))
    t=ET.SubElement(r,qw('t'));t.text=prefix;t.set(q(XML,'space'),'preserve')
    return p

def empty_p():
    p=ET.Element(qw('p'));ensure_p_format(p,'center')
    r=ET.SubElement(p,qw('r'));rp=ET.SubElement(r,qw('rPr'));sz=ET.SubElement(rp,qw('sz'));sz.set(qw('val'),'2')
    ET.SubElement(r,qw('t')).text=''
    return p

def page_width(root):
    sects=root.xpath('//w:sectPr',namespaces=NS)
    if not sects:return 9000
    s=sects[-1];pg=s.find(qw('pgSz'));mar=s.find(qw('pgMar'))
    if pg is None or mar is None:return 9000
    return int(pg.get(qw('w'),'11906'))-int(mar.get(qw('left'),'1440'))-int(mar.get(qw('right'),'1440'))

def sample_paragraph(text, ident, *, center=False, bold=False):
    p=ET.Element(qw('p'))
    p.set(q(W14,'paraId'),ident);p.set(q(W14,'textId'),'77777777')
    ensure_p_format(p,'center' if center else 'right')
    r=ET.SubElement(p,qw('r'));rp=ET.SubElement(r,qw('rPr'))
    rf=ET.SubElement(rp,qw('rFonts'))
    for k in ('ascii','hAnsi','eastAsia','cs'):rf.set(qw(k),FONT)
    ET.SubElement(rp,qw('rtl'))
    if bold:
        ET.SubElement(rp,qw('b'));ET.SubElement(rp,qw('bCs'))
    else:
        b=ET.SubElement(rp,qw('b'));b.set(qw('val'),'0')
        bcs=ET.SubElement(rp,qw('bCs'));bcs.set(qw('val'),'0')
    t=ET.SubElement(r,qw('t'));t.text=text;t.set(q(XML,'space'),'preserve')
    return p

def sample_table(width):
    rows=[
      ('١ ','مقدمة جذرية تبقى سارية في البرهان'),
      ('٢ ','لنفرض أ فرضا موقتا'),
      ('٣ ','ولنفرض ب داخل الفرض السابق'),
      ('٤ ','تشتق النتيجة ج تحت الفرضين'),
      ('٥ ','يطوى فرض ب ويستبقى ما ثبت من النطاق الداخلي'),
      ('٦ ','يطوى فرض أ وتستخرج النتيجة خارج النطاقين'),
    ]
    intervals=[(2,6),(3,5)]
    maxdepth=2;numw=820;railw=165;textw=max(5000,width-numw-railw*maxdepth)
    tbl=ET.Element(qw('tbl'));pr=ET.SubElement(tbl,qw('tblPr'))
    cap=ET.SubElement(pr,qw('tblCaption'));cap.set(qw('val'),'QabliFitchSample')
    ET.SubElement(pr,qw('bidiVisual'))
    tw=ET.SubElement(pr,qw('tblW'));tw.set(qw('w'),str(width));tw.set(qw('type'),'dxa')
    jc=ET.SubElement(pr,qw('jc'));jc.set(qw('val'),'center')
    lay=ET.SubElement(pr,qw('tblLayout'));lay.set(qw('type'),'fixed')
    bs=ET.SubElement(pr,qw('tblBorders'))
    for side in ('top','left','bottom','right','insideH','insideV'):
        z=ET.SubElement(bs,qw(side));z.set(qw('val'),'nil')
    grid=ET.SubElement(tbl,qw('tblGrid'))
    for w in [numw,railw,railw,textw]:
        z=ET.SubElement(grid,qw('gridCol'));z.set(qw('w'),str(w))
    starts={2,3}
    for n,(prefix,txt) in enumerate(rows,1):
        active=sorted([(a,b) for a,b in intervals if a<=n<b])
        d=len(active)
        tr=ET.SubElement(tbl,qw('tr'));trpr=ET.SubElement(tr,qw('trPr'));ET.SubElement(trpr,qw('cantSplit'))
        tc=ET.SubElement(tr,qw('tc'));set_cell_width(tc,numw)
        tcpr=tc.find(qw('tcPr'));ET.SubElement(tcpr,qw('noWrap'))
        tc.append(new_number_p(prefix,sample_paragraph('',SAMPLE_IDS['r1'])))
        for level in range(d):
            tc=ET.SubElement(tr,qw('tc'));set_cell_width(tc,railw);set_border(tc,'right');tc.append(empty_p())
            if n in starts and active[level][0]==n and level==d-1:set_border(tc,'bottom')
        span=maxdepth-d+1
        tc=ET.SubElement(tr,qw('tc'));set_cell_width(tc,textw+(maxdepth-d)*railw);set_gridspan(tc,span)
        if n in starts:set_border(tc,'bottom')
        p=sample_paragraph(txt,SAMPLE_IDS[f'r{n}'])
        tc.append(p)
    return tbl

def insert_fitch_sample(root,width):
    existing={pid(p) for p in root.iter(qw('p')) if pid(p)}
    sample_set=set(SAMPLE_IDS.values())
    if existing & sample_set:
        if not sample_set <= existing:
            raise ValueError('Partial Fitch sample insertion detected')
        return False
    target=next((p for p in root.iter(qw('p')) if pid(p)==SAMPLE_AFTER_PID),None)
    if target is None:raise ValueError('Fitch introduction anchor missing')
    parent=target.getparent();at=parent.index(target)+1
    items=[
      sample_paragraph('Fitch sample',SAMPLE_IDS['title'],center=True,bold=True),
      sample_paragraph('يبين هذا النموذج طريقة قراءة براهين القبليات بصيغة Fitch حيث يحدد الخط الراسي نطاق الفرض الموقت ويضع الخط الافقي تحت سطر افتتاحه حد بدء البرهان الفرعي ويظهر التداخل بزيادة خط راسي لكل فرض داخل فرض',SAMPLE_IDS['explain1']),
      sample_table(width),
      sample_paragraph('تكمن فائدة هذا العرض في ضبط تبعية كل خطوة ومنع استعمال الفرض بعد طيه وتمييز المقدمات الجذرية التي تبقى سارية من الفروض الموقتة التي تنتهي صلاحيتها بانتهاء نطاقها ولذلك تبقى المقدمة الجذرية بلا قضيب ويعود السطر بعد طي الفرض الى مستوى النطاق الاعلى',SAMPLE_IDS['explain2']),
    ]
    title_pr=items[0].find(qw('pPr'));ET.SubElement(title_pr,qw('pageBreakBefore'));ET.SubElement(title_pr,qw('keepNext'))
    explain_pr=items[1].find(qw('pPr'));ET.SubElement(explain_pr,qw('keepNext'))
    for item in items:
        parent.insert(at,item);at+=1
    return True

def make_table(group, width, audit):
    lines=[]
    originals=[]
    for p in group:
        s=text_of(p);parts=step_parts(s)
        if not parts:raise ValueError('Non-step paragraph in proof group')
        n=step_num(s)
        lines.append({'n':n,'text':s,'partition':is_partition(s),'p':p})
        originals.append(s)
    gp=pid(group[0]) or ''
    intervals,meta=infer_scopes(lines,gp)
    # active intervals must be properly nested
    for i,(a,b) in enumerate(intervals):
        for c,d in intervals[i+1:]:
            if a<c<b<d:raise ValueError(f'Crossing Fitch scopes in {gp}: {(a,b)} {(c,d)}')
    maxdepth=max([sum(1 for a,b in intervals if a<=x['n']<b) for x in lines] or [0])
    numw=820;railw=165
    textw=max(5000,width-numw-railw*maxdepth)

    tbl=ET.Element(qw('tbl'))
    pr=ET.SubElement(tbl,qw('tblPr'))
    cap=ET.SubElement(pr,qw('tblCaption'));cap.set(qw('val'),'QabliFitch')
    ET.SubElement(pr,qw('bidiVisual'))
    tw=ET.SubElement(pr,qw('tblW'));tw.set(qw('w'),str(width));tw.set(qw('type'),'dxa')
    jc=ET.SubElement(pr,qw('jc'));jc.set(qw('val'),'center')
    lay=ET.SubElement(pr,qw('tblLayout'));lay.set(qw('type'),'fixed')
    borders=ET.SubElement(pr,qw('tblBorders'))
    for side in ('top','left','bottom','right','insideH','insideV'):
        z=ET.SubElement(borders,qw(side));z.set(qw('val'),'nil')
    grid=ET.SubElement(tbl,qw('tblGrid'))
    for w in [numw]+[railw]*maxdepth+[textw]:
        z=ET.SubElement(grid,qw('gridCol'));z.set(qw('w'),str(w))

    starts={a for a,b in intervals}
    for line in lines:
        n=line['n'];p=line['p'];orig=line['text'];prefix,rest=step_parts(orig)
        strip_prefix(p,prefix)
        if text_of(p)!=rest:raise ValueError(f'Text split mismatch {pid(p)}')
        ensure_p_format(p,'right');apply_font(p)
        active=sorted([(a,b) for a,b in intervals if a<=n<b],key=lambda x:(x[0],-x[1]))
        d=len(active)
        tr=ET.SubElement(tbl,qw('tr'));trpr=ET.SubElement(tr,qw('trPr'));ET.SubElement(trpr,qw('cantSplit'))
        tc=ET.SubElement(tr,qw('tc'));set_cell_width(tc,numw)
        tcpr=tc.find(qw('tcPr'));ET.SubElement(tcpr,qw('noWrap'))
        tc.append(new_number_p(prefix,p))
        for level in range(d):
            tc=ET.SubElement(tr,qw('tc'));set_cell_width(tc,railw);set_border(tc,'right');tc.append(empty_p())
            if n in starts and active[level][0]==n and level==d-1:
                set_border(tc,'bottom')
        span=maxdepth-d+1
        tc=ET.SubElement(tr,qw('tc'));set_cell_width(tc,textw+(maxdepth-d)*railw);set_gridspan(tc,span)
        if n in starts and any(a==n for a,b in active):set_border(tc,'bottom')
        tc.append(p)
        # exact row text reconstruction
        if prefix+text_of(p)!=orig:raise ValueError(f'Row reconstruction mismatch {pid(p)}')
    audit.append({'first_anchor':pid(group[0]),'last_anchor':pid(group[-1]),'steps':len(group),
                  'intervals':[list(x) for x in intervals],'max_depth':maxdepth,'scope_meta':meta,
                  'original_text_sha256':hashlib.sha256('\n'.join(originals).encode()).hexdigest()})
    return tbl

def collect_groups(body,start_i,end_i):
    groups=[];g=[]
    children=list(body)
    for x in children[start_i:end_i]:
        if x.tag==qw('p') and step_num(text_of(x)) is not None:
            n=step_num(text_of(x))
            if g and n!=step_num(text_of(g[-1]))+1:
                groups.append(g);g=[]
            g.append(x)
        else:
            if g:groups.append(g);g=[]
    if g:groups.append(g)
    return groups

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('input',type=Path)
    ap.add_argument('output',type=Path)
    ap.add_argument('--audit',type=Path,required=True)
    args=ap.parse_args()
    if args.input.resolve()==args.output.resolve():raise SystemExit('input and output must differ')
    with ZipFile(args.input) as z:
        raw=z.read('word/document.xml')
    root=ET.fromstring(raw)
    width=page_width(root)
    insert_fitch_sample(root,width)
    body=root.find(qw('body'))
    children=list(body)
    def child_has_pid(x,wanted):
        return any(pid(p)==wanted for p in x.iter(qw('p')))
    start=next(i for i,x in enumerate(children) if child_has_pid(x,START_PID))
    end=next(i for i,x in enumerate(children) if child_has_pid(x,END_PID))+1
    # refuse accidental double-application
    if root.xpath('//w:tblCaption[@w:val="QabliFitch"]',namespaces=NS):
        raise SystemExit('Qabli Fitch formatting already present')
    groups=collect_groups(body,start,end)
    source_step_text={pid(p):text_of(p) for g in groups for p in g}
    source_ids=list(source_step_text)
    audit=[]
    # replace each group in-place, longest/last positions first
    for group in reversed(groups):
        first=group[0];parent=first.getparent()
        if any(p.getparent() is not parent for p in group):raise ValueError('Proof group has mixed parents')
        indices=[parent.index(p) for p in group]
        if indices!=list(range(indices[0],indices[0]+len(group))):raise ValueError('Non-contiguous proof group')
        at=indices[0]
        for p in group:parent.remove(p)
        table=make_table(group,width,audit)
        parent.insert(at,table)
    audit.reverse()
    # verify all source paragraph IDs survived and each source text is exactly reconstructible.
    seen={}
    for tbl in root.xpath('//w:tbl[w:tblPr/w:tblCaption[@w:val="QabliFitch"]]',namespaces=NS):
        for tr in tbl.findall(qw('tr')):
            cells=tr.findall(qw('tc'))
            if not cells:continue
            numtxt=''.join(text_of(p) for p in cells[0].iter(qw('p')))
            srcps=[p for tc in cells[1:] for p in tc.iter(qw('p')) if pid(p) in source_step_text]
            if len(srcps)!=1:raise ValueError('Each Fitch row must contain exactly one source paragraph')
            p=srcps[0];seen[pid(p)]=numtxt+text_of(p)
    if set(seen)!=set(source_step_text):raise ValueError('Source step paragraph identity changed')
    bad={k:(source_step_text[k],seen[k]) for k in source_step_text if source_step_text[k]!=seen[k]}
    if bad:raise ValueError(f'Literal step text changed for {len(bad)} paragraphs')
    outxml=ET.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
    args.output.parent.mkdir(parents=True,exist_ok=True)
    tmp=args.output.with_suffix(args.output.suffix+'.tmp')
    with ZipFile(args.input) as zin,ZipFile(tmp,'w') as zout:
        zout.comment=zin.comment
        for m in zin.infolist():
            zout.writestr(copy(m),outxml if m.filename=='word/document.xml' else zin.read(m.filename))
    with ZipFile(args.input) as a,ZipFile(tmp) as b:
        if b.testzip() is not None:raise ValueError('Corrupt output Word file')
        if a.namelist()!=b.namelist():raise ValueError('Word package membership changed')
        for n in a.namelist():
            if n!='word/document.xml' and a.read(n)!=b.read(n):raise ValueError(f'Unexpected package change: {n}')
    os.replace(tmp,args.output)
    report={
      'input':str(args.input),'input_sha256':hashlib.sha256(args.input.read_bytes()).hexdigest(),
      'output':str(args.output),'output_sha256':hashlib.sha256(args.output.read_bytes()).hexdigest(),
      'range':{'start_para_id':START_PID,'end_para_id':END_PID},
      'proof_groups':len(groups),'formatted_steps':len(source_step_text),
      'groups_with_scopes':sum(bool(x['intervals']) for x in audit),
      'scope_intervals':sum(len(x['intervals']) for x in audit),
      'max_depth':max([x['max_depth'] for x in audit] or [0]),
      'literal_step_text_preserved':True,'non_document_parts_preserved':True,
      'groups':audit,
    }
    args.audit.parent.mkdir(parents=True,exist_ok=True)
    args.audit.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:v for k,v in report.items() if k!='groups'},ensure_ascii=False))

if __name__=='__main__':main()
