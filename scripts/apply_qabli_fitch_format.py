#!/usr/bin/env python3
from __future__ import annotations
from copy import copy, deepcopy
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as ET
import argparse, json, re, hashlib, os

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
SAMPLE_IDS={
 '6F17C001','6F17C002','6F17C003',
 '6F17C011','6F17C012','6F17C013','6F17C014','6F17C015','6F17C016'
}
ARABIC_DIGITS=str.maketrans('٠١٢٣٤٥٦٧٨٩۰۱۲۳۴۵۶۷۸۹','01234567890123456789')
ARABIC_ALEF=str.maketrans({'إ':'ا','أ':'ا','آ':'ا','ٱ':'ا'})

# Hand-read scope corrections. These are merged with the structural inference;
# they are not a substitute for the completeness checks below.
MANUAL={
 '033A001B':[(4,6)],
 '1DC481AC':[(1,7)],
 '7A25E8C0':[(2,7)],
 '59601801':[(2,13),(4,7)],
 '6FD42331':[(1,7)],
 '1E3D3324':[(3,19),(6,14)],
 '7510B990':[(1,7)],
 '632C4026':[(2,7)],
 '791B3BEB':[(1,10)],
 '1A26E59C':[(1,6)],
 '6635F017':[(1,6)],
 '22CD80D8':[(1,61),(3,7),(11,16),(13,16),(17,27),(19,23),(23,26),(28,38),(38,48)],
 '6E4BDD07':[(1,74),(3,17),(5,11),(12,16),(17,28),(19,24),(24,28),(28,38),(30,34),(34,38)],
 '013C0899':[
   (1,134),(3,11),(5,9),(11,25),(13,20),(23,25),
   (25,60),(27,41),(31,39),(33,35),(35,39),(41,60),(44,50),(52,60),(55,57),(57,60),
   (60,74),(62,64),(64,67),(67,73),
   (75,94),(78,81),(85,92),
   (94,104),(96,100),(102,104),
   (104,118),(106,108),(108,112),(112,114),(114,118),
   (118,126),(119,125),(121,123),
   (126,134),(128,130),(130,134),
 ],
 '79AE52A5':[(12,17),(18,23)],
 '7BEBA78D':[(1,29),(6,10),(8,9),(9,10),(12,19),(14,15),(15,19),(20,29),(22,23),(23,29),(27,28),(28,29)],
 '7C5872FA':[(1,6),(2,3),(3,4),(4,5),(5,6)],
 '2E74B083':[(11,16),(13,16),(17,27),(19,23),(23,26),(28,38),(38,48)],
 '485417F9':[(28,37),(30,34),(34,37),(49,58)],
 '5B6324DC':[(1,8),(3,4),(4,8)],
 '4804FDF1':[(1,6),(3,4),(4,5)],
 '27821ECF':[(1,9),(3,4),(4,8),(5,6),(6,8)],
 '39642160':[(1,7),(3,4),(4,7)],
 '1D9EB8C0':[(1,10),(3,4),(4,9),(6,7),(7,9)],
 '76E3001C':[(2,7),(7,10)],
 '76E3004F':[(2,4),(3,4),(7,8)],
 '3767696F':[(3,5)],
 '61B8080F':[(11,13)],
 '76E30013':[(1,4)],
 '141556D5':[(1,11),(3,4),(4,10),(5,6),(6,10),(8,9),(9,10),(11,18)],
}

ROOT_OVERRIDES={
 '7BEBA78D':{11,24},
 '013C0899':{76},
 '76E30013':{5},
 '76E3001C':{11,12},
 '76E30034':{6},
 '76E3005B':{4},
}

MANUAL_AUTHORITATIVE={
 '2E74B083','485417F9','5B6324DC','4804FDF1','27821ECF','39642160','1D9EB8C0','7C5872FA','7BEBA78D',
 '013C0899','3767696F','61B8080F','76E30013','76E3001C','76E3004F','141556D5'
}


def norm(s:str)->str:
    return s.translate(ARABIC_DIGITS).translate(ARABIC_ALEF)

def text_of(p):
    return ''.join((e.text or '') for e in p.iter() if e.tag in (qw('t'),q(M,'t')))

def pid(p):
    return p.get(q(W14,'paraId'))

def step_parts(s):
    m=re.match(r'^(\s*[0-9٠-٩۰-۹]+[.)،:]?\s+)(.*)$',s,re.S)
    return (m.group(1),m.group(2)) if m else None

def step_num(s):
    z=step_parts(s)
    if not z:return None
    m=re.search(r'[0-9٠-٩۰-۹]+',z[0])
    return int(m.group().translate(ARABIC_DIGITS)) if m else None

def body_text(s):
    z=step_parts(s)
    return z[1] if z else s

def parens(s):
    return [x.strip() for x in re.findall(r'\(([^()]*)\)',norm(body_text(s)))]

def citation_annotation(x):
    y=x.strip()
    return any(y.startswith(k) for k in (
      'بالاستناد','استناد','خطوة','نتيجة','ملاحظة','تعريف','بحسب','بمقتضى',
      'تنبيه','تحرير محل','تحرير الاعتراض','اشتقاق','بناء شاهد','حساب'
    ))

def self_annotations(s):
    return [x for x in parens(s) if not citation_annotation(x)]

def starts_assumption(s):
    t=norm(body_text(s)).strip()
    return any(t.startswith(k) for k in (
      'لنفرض ','ولنفرض ','فلنفرض ','لنفترض ','ولنفترض ','فلنفترض ',
      'افترض ','افرض ','على فرض '
    ))

def embedded_assumption_start(s):
    t=norm(body_text(s)).strip()
    return bool(
      re.search(r'(?:^|[.،؛]\s*)(?:يضاف|نضيف|اضف|أضف)[^.،؛]{0,80}\b(?:الفرض|فرض)\b',t)
      or re.search(r'افتح\s+اشتقاقا\s+بفرض',t)
      or re.search(r'اضف\s+اليه\s+مؤقتا\s+فرض',t)
    )

def implicit_branch_start(s):
    t=norm(body_text(s)).strip()
    pats=(
      'ان ','وان ','فان ','ان كان ','وان كان ','فان كان ','ان لم ','وان لم ','فان لم ',
      'اذا كان ','واذا كان ','فاذا كان ',
      'في شق ','وفي شق ','ففي شق ','في الشق ','وفي الشق ','ففي الشق ',
      'الشق الاول ','الشق الأول ','والشق الثاني ','الشق الثاني ',
      'في القسم ','وفي القسم ','ففي القسم ','في الفرع ','وفي الفرع ','ففي الفرع '
    )
    return t.startswith(pats)

def is_partition(s):
    t=norm(body_text(s)).strip()
    return (
      t.startswith('اما ') or t.startswith('فاما ') or t.startswith('واما ')
      or any('حصر' in x or 'قسمة' in x or 'تقسيم' in x for x in self_annotations(s))
    )

def references(s):
    t=norm(s)
    out=set()
    for m in re.finditer(r'الخطو(?:ة|تين|ات)\s+([0-9]+(?:\s*(?:،|,|و|الى|إلى|–|-)\s*[0-9]+)*)',t):
        chunk=m.group(1)
        vals=[int(x) for x in re.findall(r'\d+',chunk)]
        out.update(vals)
        if len(vals)==2 and re.search(r'(?:الى|إلى|–|-)',chunk):
            a,b=vals
            if a<=b and b-a<=300:
                out.update(range(a,b+1))
    for m in re.finditer(r'(?:فرض|نفي|سلب)\s+(?:في\s+)?(?:الخطوة\s+)?([0-9]+)',t):
        out.add(int(m.group(1)))
    # bare references in compact source annotations such as "(فرض، 12)"
    for ann in self_annotations(s):
        if ann.startswith('فرض') or ann.startswith('فرع'):
            out.update(int(x) for x in re.findall(r'\d+',ann))
    return sorted(out)

def assumption_annotation_kind(s):
    anns=self_annotations(s)
    strong_terms=(
      'فرض الخلف','هذا هو فرض الخلف','فرض الشق','فرض اختبار','فرض الاختبار',
      'فرض اختلال','فرض تحقق','فرض السلب','فرض النفي','فرض عدم','فرض مضاف',
      'فرض مادة التناقض','فرض الفرع','فرض المعارض','فرض احد طرفي','فرض الطرف المقابل','نقيض المطلوب'
    )
    if any(any(k in x for k in strong_terms) for x in anns):
        return 'strong'
    if any(x.startswith('فرض') or x.startswith('فرع') for x in anns):
        return 'local'
    return None

def candidate_lines(lines):
    partitions=[x['n'] for x in lines if x['partition']]
    out=[]
    for i,x in enumerate(lines):
        n=x['n']; s=x['text']; t=norm(body_text(s)).strip()
        kind=assumption_annotation_kind(s)
        verb=starts_assumption(s)
        embedded=embedded_assumption_start(s)
        implicit=implicit_branch_start(s) and not x['partition']
        refs=references(s)
        prevparts=[p for p in partitions if p<n]
        parent=None
        for p in reversed(prevparts):
            if p in refs:
                parent=p;break
        if parent is None and prevparts:
            # An implicit branch belongs to a division only when it occurs
            # immediately under it; distant conditionals are ordinary prose.
            if implicit and n-prevparts[-1]<=2:
                parent=prevparts[-1]
            elif n-prevparts[-1]<=2 and verb:
                parent=prevparts[-1]
        branch=(
          parent is not None and (implicit or verb or kind is not None)
          or 'القسم الاول' in t or 'القسم الأول' in t
          or 'القسم الثاني' in t or 'الشق الاول' in t or 'الشق الثاني' in t
        )
        if not (verb or embedded or kind is not None or (implicit and parent is not None)):
            continue
        if branch:
            ck='branch'
        elif kind=='strong':
            ck='strong'
        elif kind=='local':
            # Parentless inline "(فرض)" clauses do not open a visual scope
            # unless the line actually opens/adds an assumption.  This avoids
            # turning explanatory conditional clauses into fake subproofs.
            plain_root=(parent is None and not (verb or embedded))
            if n==lines[0]['n'] and parent is None:
                plain_root=True
            ck='root' if plain_root else 'local'
        elif n==lines[0]['n'] and not embedded:
            ck='root'
        else:
            ck='local'
        if n==lines[0]['n'] and kind=='strong':
            ck='strong'
        out.append({'n':n,'kind':ck,'partition':parent,'refs':refs,
                    'implicit_branch':implicit,'embedded_open':embedded})
    return out

def close_info(s):
    t=norm(body_text(s))
    close=bool(re.search(
      r'(?:يرد|ترد|يسقط|سقط|يبطل|بطل|يطوى|تطوى|ينتفي|انتفى|يمتنع|رد)\s+[^.،؛]{0,60}(?:الفرض|فرض|النفي|نفي|السلب|سلب)'
      r'|(?:الفرض|فرض|النفي|نفي|السلب|سلب)\s+[^.،؛]{0,45}(?:يرد|يسقط|يبطل|يطوى)',
      t
    ))
    nums=[]
    for m in re.finditer(r'(?:فرض|نفي|سلب)\s+(?:في\s+)?(?:الخطوة\s+)?([0-9]+)',t):
        nums.append(int(m.group(1)))
    return close,nums

def contradiction(s):
    t=norm(body_text(s))
    return bool(re.search(
      r'تناقض|محال|يخالف|اجتمع[^.]{0,80}(?:نقيض|سلب|رفع)|يجتمع[^.]{0,80}(?:نقيض|سلب|رفع)'
      r'|يثبت[^.]{0,80}و(?:ي|ت)?سلب|ثبت[^.]{0,80}وسلب',
      t
    ))

def conclusionish(s):
    t=norm(body_text(s)).strip()
    starts=('فيثبت','فثبت','ثبت','يثبت','اذن','إذن','فينتج','ينتج','فيتعين','فتعين',
            'حصل','فتحصل','فكل','وبذلك','وعليه','فبذلك','فلا يبقى','في الحالتين','وفي الحالتين')
    return t.startswith(starts) or any('نتيجة' in x for x in parens(s))

def interval_cross(a,b,c,d):
    return (a<c<b<d) or (c<a<d<b)

def dependency_closure(lines):
    deps={}
    known={}
    nums={x['n'] for x in lines}
    for x in lines:
        direct={r for r in references(x['text']) if r in nums and r<x['n']}
        full=set(direct)
        for r in direct:
            full.update(known.get(r,set()))
        known[x['n']]=full
        deps[x['n']]=full
    return deps

def infer_scopes(lines, group_pid):
    byn={x['n']:x for x in lines}
    cands=candidate_lines(lines)
    for c in cands:
        if c['n'] in ROOT_OVERRIDES.get(group_pid,set()):
            c['kind']='root'
    temp=[c for c in cands if c['kind']!='root']
    roots=[c['n'] for c in cands if c['kind']=='root']
    if group_pid in MANUAL_AUTHORITATIVE:
        intervals=sorted([tuple(x) for x in MANUAL.get(group_pid,[])],key=lambda z:(z[0],-z[1]))
        starts={a for a,b in intervals}
        unresolved=[c['n'] for c in temp if c['n'] not in starts]
        crossing=[]
        for i,(a,b) in enumerate(intervals):
            for c,d in intervals[i+1:]:
                if interval_cross(a,b,c,d):crossing.append(((a,b),(c,d)))
        return intervals,{
          'candidates':cands,'temporary':[c['n'] for c in temp],'roots':roots,
          'unresolved':unresolved,
          'reasons':{str(a):'manual-authoritative' for a,b in intervals},
          'crossing':crossing,
          'structural_markers':[x['n'] for x in lines if starts_assumption(x['text'])
             or embedded_assumption_start(x['text']) or assumption_annotation_kind(x['text']) is not None
             or x['partition'] or close_info(x['text'])[0] or contradiction(x['text'])],
        }
    ends={}
    reasons={}

    # 1. Explicit discharges.
    for i,x in enumerate(lines):
        isclose,nums=close_info(x['text'])
        if not isclose:continue
        open_now=[c for c in temp if c['n']<x['n'] and c['n'] not in ends]
        targets=[c for c in open_now if c['n'] in nums]
        if not targets and i>0 and contradiction(lines[i-1]['text']):
            prevrefs=set(references(lines[i-1]['text']))
            targets=[c for c in open_now if c['n'] in prevrefs]
        if not targets and open_now:
            # Generic "يرد الفرض": innermost currently open temporary assumption.
            targets=[open_now[-1]]
        for c in targets:
            ends[c['n']]=x['n'];reasons[c['n']]=f'explicit-discharge@{x["n"]}'

    # 2. Case branches: sibling branch closes before the next sibling.
    bypart={}
    for c in temp:
        if c['kind']=='branch' and c['partition'] is not None:
            bypart.setdefault(c['partition'],[]).append(c)
    for p,ss in bypart.items():
        ss=sorted(ss,key=lambda c:c['n'])
        for a,b in zip(ss,ss[1:]):
            if a['n'] not in ends:
                ends[a['n']]=b['n'];reasons[a['n']]=f'next-case@{b["n"]}'
        if ss:
            last=ss[-1]
            if last['n'] not in ends:
                # The synthesis must actually depend on the division or on
                # more than one sibling branch; mere proximity is insufficient.
                starts={c['n'] for c in ss}
                later=[x for x in lines if x['n']>last['n']]
                syn=None
                for x in later:
                    rr=set(references(x['text']))
                    if p in rr or len(rr & starts)>=2:
                        syn=x;break
                if syn is None:
                    syn=next((x for x in later if conclusionish(x['text']) and
                              any(r<last['n'] for r in references(x['text']))),None)
                if syn is not None:
                    ends[last['n']]=syn['n'];reasons[last['n']]=f'case-synthesis@{syn["n"]}'

    # 3. Contradiction followed by a result/discharge line.
    for c in temp:
        if c['n'] in ends:continue
        after=[x for x in lines if x['n']>c['n']]
        for j,x in enumerate(after):
            if not contradiction(x['text']):continue
            refs=set(references(x['text']))
            if refs and c['n'] not in refs and c['kind']=='strong':
                continue
            if j+1<len(after) and (conclusionish(after[j+1]['text']) or close_info(after[j+1]['text'])[0]):
                ends[c['n']]=after[j+1]['n'];reasons[c['n']]=f'contradiction-result@{after[j+1]["n"]}'
                break

    # 4. Local/test assumptions without their own discharge inherit the end of
    #    the nearest already-closed outer temporary scope when nested inside it.
    changed=True
    while changed:
        changed=False
        for c in temp:
            if c['n'] in ends:continue
            outers=[(a,b) for a,b in ends.items() if a<c['n']<b]
            if outers:
                a,b=min(outers,key=lambda z:z[1]-z[0])
                ends[c['n']]=b;reasons[c['n']]=f'inherit-outer@{a}-{b}';changed=True

    # 5. Sequential test blocks: a later independent temporary assumption starts
    #    a new block after a result, so the preceding local/test block closes there.
    for idx,c in enumerate(temp):
        if c['n'] in ends:continue
        later=[d for d in temp[idx+1:] if d['n']>c['n']]
        for d in later:
            between=[x for x in lines if c['n']<x['n']<d['n']]
            if any(conclusionish(x['text']) for x in between):
                ends[c['n']]=d['n'];reasons[c['n']]=f'next-independent-block@{d["n"]}'
                break

    # 6. Dependency-driven closure for later local/test assumptions.
    # A later explicit assumption is not silently promoted to a root premise.
    depmap=dependency_closure(lines)
    final=lines[-1]
    for c in temp:
        if c['n'] in ends:continue
        a=c['n']
        dependent=[x['n'] for x in lines if x['n']>a and a in depmap.get(x['n'],set())]
        if not dependent:continue
        last=max(dependent)
        after=[x for x in lines if x['n']>last]
        exit_line=next((x for x in after if conclusionish(x['text']) or x['partition'] or
                        any(d['n']==x['n'] for d in temp)),None)
        if exit_line is not None:
            ends[a]=exit_line['n'];reasons[a]=f'dependency-exit@{exit_line["n"]}'
        elif last<final['n']:
            ends[a]=last+1;reasons[a]=f'dependency-last@{last}'
 
    # 7. Strong assumptions can close at the final synthesis when no explicit
    #    discharge wording is present.
    for c in temp:
        if c['n'] in ends:continue
        if c['kind']=='strong' and final['n']>c['n'] and conclusionish(final['text']):
            ends[c['n']]=final['n'];reasons[c['n']]=f'final-synthesis@{final["n"]}'

    # Merge hand-read intervals. Manual start/end wins for the same start.
    for a,b in MANUAL.get(group_pid,[]):
        ends[a]=b;reasons[a]='manual-reading'

    # Last safe closure for a local branch is the end of its enclosing manual or
    # inferred parent scope. We do not invent an unbounded bar.
    changed=True
    while changed:
        changed=False
        for c in temp:
            if c['n'] in ends:continue
            outers=[(a,b) for a,b in ends.items() if a<c['n']<b]
            if outers:
                a,b=min(outers,key=lambda z:z[1]-z[0])
                ends[c['n']]=b;reasons[c['n']]=f'inherit-parent@{a}-{b}';changed=True

    unresolved=[c for c in temp if c['n'] not in ends]
    intervals=sorted([(a,b) for a,b in ends.items() if a in byn and b>a],key=lambda z:(z[0],-z[1]))

    # Remove exact duplicates and ensure proper nesting.
    intervals=list(dict.fromkeys(intervals))
    crossing=[]
    for i,(a,b) in enumerate(intervals):
        for c,d in intervals[i+1:]:
            if interval_cross(a,b,c,d):
                crossing.append(((a,b),(c,d)))

    return intervals,{
      'candidates':cands,
      'temporary':[c['n'] for c in temp],
      'roots':roots,
      'unresolved':[c['n'] for c in unresolved],
      'reasons':{str(k):v for k,v in sorted(reasons.items())},
      'crossing':crossing,
      'structural_markers':[
          x['n'] for x in lines
          if starts_assumption(x['text']) or assumption_annotation_kind(x['text']) is not None
             or x['partition'] or close_info(x['text'])[0] or contradiction(x['text'])
      ],
    }

def set_border(tc, side, val='single', sz='9', color='000000'):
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
    x=pr.find(qw('tcW'))
    if x is None:x=ET.SubElement(pr,qw('tcW'))
    x.set(qw('w'),str(w));x.set(qw('type'),'dxa')
    if pr.find(qw('vAlign')) is None:
        v=ET.SubElement(pr,qw('vAlign'));v.set(qw('val'),'top')
    mar=pr.find(qw('tcMar'))
    if mar is None:mar=ET.SubElement(pr,qw('tcMar'))
    for side in ('top','bottom','left','right'):
        z=mar.find(qw(side))
        if z is None:z=ET.SubElement(mar,qw(side))
        z.set(qw('w'),'0' if side in ('top','bottom') else '45');z.set(qw('type'),'dxa')

def set_gridspan(tc,n):
    if n<=1:return
    pr=tc.find(qw('tcPr'))
    if pr is None:pr=ET.SubElement(tc,qw('tcPr'))
    x=ET.SubElement(pr,qw('gridSpan'));x.set(qw('val'),str(n))

def ensure_p_format(p,align='right'):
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
            raise ValueError('step prefix not contiguous')
        t.text=s[take:]
        if t.text.startswith(' ') or t.text.endswith(' '):t.set(q(XML,'space'),'preserve')
        remaining-=take
    if remaining:raise ValueError('could not remove prefix')

def prepend_prefix(p,prefix):
    # restore a prefix removed by an earlier Fitch table without changing the
    # remainder of the source paragraph.
    first_run=p.find(qw('r'))
    r=ET.Element(qw('r'))
    if first_run is not None and first_run.find(qw('rPr')) is not None:
        r.append(deepcopy(first_run.find(qw('rPr'))))
    t=ET.SubElement(r,qw('t'));t.text=prefix;t.set(q(XML,'space'),'preserve')
    at=1 if p.find(qw('pPr')) is not None else 0
    p.insert(at,r)

def new_number_p(prefix,source_p):
    p=ET.Element(qw('p'));ensure_p_format(p,'center')
    r=ET.SubElement(p,qw('r'))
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
    r=ET.SubElement(p,qw('r'));rp=ET.SubElement(r,qw('rPr'))
    sz=ET.SubElement(rp,qw('sz'));sz.set(qw('val'),'2')
    ET.SubElement(r,qw('t')).text=''
    return p

def page_width(root):
    sects=root.xpath('//w:sectPr',namespaces=NS)
    if not sects:return 9000
    s=sects[-1];pg=s.find(qw('pgSz'));mar=s.find(qw('pgMar'))
    if pg is None or mar is None:return 9000
    return int(pg.get(qw('w'),'11906'))-int(mar.get(qw('left'),'1440'))-int(mar.get(qw('right'),'1440'))

def unwrap_existing(root):
    # Remove the previously inserted explanatory sample.
    for p in list(root.iter(qw('p'))):
        if pid(p) in SAMPLE_IDS:
            par=p.getparent()
            if par is not None:par.remove(p)
    for tbl in list(root.xpath('//w:tbl[w:tblPr/w:tblCaption[@w:val="QabliFitchSample"]]',namespaces=NS)):
        par=tbl.getparent()
        if par is not None:par.remove(tbl)

    tables=list(root.xpath('//w:tbl[w:tblPr/w:tblCaption[@w:val="QabliFitch"]]',namespaces=NS))
    restored=0
    for tbl in tables:
        parent=tbl.getparent();at=parent.index(tbl)
        out=[]
        for tr in tbl.findall(qw('tr')):
            cells=tr.findall(qw('tc'))
            if not cells:continue
            prefix=''.join(text_of(p) for p in cells[0].iter(qw('p')))
            srcps=[p for tc in cells[1:] for p in tc.iter(qw('p')) if pid(p)]
            if len(srcps)!=1:
                raise ValueError('cannot unwrap Fitch row uniquely')
            p=srcps[0]
            pp=p.getparent();pp.remove(p)
            if prefix and not text_of(p).startswith(prefix):
                prepend_prefix(p,prefix)
            out.append(p);restored+=1
        parent.remove(tbl)
        for p in out:
            parent.insert(at,p);at+=1
    return len(tables),restored

def collect_groups(body,start_i,end_i):
    groups=[];g=[]
    for x in list(body)[start_i:end_i]:
        if x.tag==qw('p') and step_num(text_of(x)) is not None:
            n=step_num(text_of(x))
            if g and n!=step_num(text_of(g[-1]))+1:
                groups.append(g);g=[]
            g.append(x)
        else:
            if g:groups.append(g);g=[]
    if g:groups.append(g)
    return groups

def make_table(group,width,audit):
    lines=[];originals=[]
    for p in group:
        s=text_of(p);z=step_parts(s)
        if not z:raise ValueError('non-step in proof group')
        lines.append({'n':step_num(s),'text':s,'partition':is_partition(s),'p':p})
        originals.append(s)
    gp=pid(group[0]) or ''
    intervals,meta=infer_scopes(lines,gp)
    maxdepth=max([sum(1 for a,b in intervals if a<=x['n']<b) for x in lines] or [0])
    numw=760;railw=175;textw=max(5000,width-numw-railw*maxdepth)
    tbl=ET.Element(qw('tbl'));pr=ET.SubElement(tbl,qw('tblPr'))
    cap=ET.SubElement(pr,qw('tblCaption'));cap.set(qw('val'),'QabliFitch')
    ET.SubElement(pr,qw('bidiVisual'))
    tw=ET.SubElement(pr,qw('tblW'));tw.set(qw('w'),str(width));tw.set(qw('type'),'dxa')
    jc=ET.SubElement(pr,qw('jc'));jc.set(qw('val'),'center')
    lay=ET.SubElement(pr,qw('tblLayout'));lay.set(qw('type'),'fixed')
    bs=ET.SubElement(pr,qw('tblBorders'))
    for side in ('top','left','bottom','right','insideH','insideV'):
        z=ET.SubElement(bs,qw(side));z.set(qw('val'),'nil')
    grid=ET.SubElement(tbl,qw('tblGrid'))
    for w in [numw]+[railw]*maxdepth+[textw]:
        z=ET.SubElement(grid,qw('gridCol'));z.set(qw('w'),str(w))

    starts={a for a,b in intervals}
    for line in lines:
        n=line['n'];p=line['p'];orig=line['text'];prefix,rest=step_parts(orig)
        strip_prefix(p,prefix)
        if text_of(p)!=rest:raise ValueError(f'text split mismatch {pid(p)}')
        ensure_p_format(p,'right');apply_font(p)
        active=sorted([(a,b) for a,b in intervals if a<=n<b],key=lambda z:(z[0],-z[1]))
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
        if n in starts:set_border(tc,'bottom')
        tc.append(p)
        if prefix+text_of(p)!=orig:raise ValueError(f'row reconstruction mismatch {pid(p)}')
    audit.append({
      'first_anchor':pid(group[0]),'last_anchor':pid(group[-1]),'steps':len(group),
      'intervals':[list(x) for x in intervals],'max_depth':maxdepth,'scope_meta':meta,
      'active_scopes_by_line':[
          {'n':x['n'],'active':[[a,b] for a,b in intervals if a<=x['n']<b]}
          for x in lines
      ],
      'diagnostic_lines':[{'n':x['n'],'text':x['text']} for x in lines]
          if meta['unresolved'] or meta['crossing'] else [],
      'original_text_sha256':hashlib.sha256('\n'.join(originals).encode()).hexdigest()
    })
    return tbl

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('input',type=Path)
    ap.add_argument('output',type=Path)
    ap.add_argument('--audit',type=Path,required=True)
    args=ap.parse_args()
    if args.input.resolve()==args.output.resolve():raise SystemExit('input and output must differ')
    with ZipFile(args.input) as z:raw=z.read('word/document.xml')
    root=ET.fromstring(raw)
    old_tables,restored=unwrap_existing(root)
    width=page_width(root)
    body=root.find(qw('body'));children=list(body)
    def has_pid(x,wanted):return any(pid(p)==wanted for p in x.iter(qw('p')))
    start=next(i for i,x in enumerate(children) if has_pid(x,START_PID))
    end=next(i for i,x in enumerate(children) if has_pid(x,END_PID))+1
    groups=collect_groups(body,start,end)
    source_step_text={pid(p):text_of(p) for g in groups for p in g}
    if None in source_step_text:raise ValueError('missing paragraph id in source steps')
    audit=[]
    for group in reversed(groups):
        first=group[0];parent=first.getparent()
        if any(p.getparent() is not parent for p in group):raise ValueError('mixed proof parents')
        indices=[parent.index(p) for p in group]
        if indices!=list(range(indices[0],indices[0]+len(group))):raise ValueError('noncontiguous proof group')
        at=indices[0]
        for p in group:parent.remove(p)
        parent.insert(at,make_table(group,width,audit))
    audit.reverse()

    seen={}
    for tbl in root.xpath('//w:tbl[w:tblPr/w:tblCaption[@w:val="QabliFitch"]]',namespaces=NS):
        for tr in tbl.findall(qw('tr')):
            cells=tr.findall(qw('tc'))
            if not cells:continue
            numtxt=''.join(text_of(p) for p in cells[0].iter(qw('p')))
            srcps=[p for tc in cells[1:] for p in tc.iter(qw('p')) if pid(p) in source_step_text]
            if len(srcps)!=1:raise ValueError('each Fitch row must contain one source paragraph')
            p=srcps[0];seen[pid(p)]=numtxt+text_of(p)
    if set(seen)!=set(source_step_text):raise ValueError('source paragraph identity changed')
    bad={k:(source_step_text[k],seen[k]) for k in source_step_text if source_step_text[k]!=seen[k]}
    if bad:raise ValueError(f'literal text changed in {len(bad)} steps')

    temporary=sum(len(x['scope_meta']['temporary']) for x in audit)
    intervals=sum(len(x['intervals']) for x in audit)
    unresolved=sum(len(x['scope_meta']['unresolved']) for x in audit)
    crossing=sum(len(x['scope_meta']['crossing']) for x in audit)
    suspicious_zero=[
      x['first_anchor'] for x in audit
      if not x['intervals'] and (
        x['scope_meta'].get('temporary')
        or any(c.get('implicit_branch') or c.get('embedded_open')
               for c in x['scope_meta'].get('candidates',[])
               if c.get('kind')!='root')
      )
    ]
    report={
      'input':str(args.input),'input_sha256':hashlib.sha256(args.input.read_bytes()).hexdigest(),
      'range':{'start_para_id':START_PID,'end_para_id':END_PID},
      'unwrapped_previous_fitch_tables':old_tables,'restored_previous_steps':restored,
      'proof_groups':len(groups),'formatted_steps':len(source_step_text),
      'temporary_assumptions':temporary,'scope_intervals':intervals,
      'groups_with_scopes':sum(bool(x['intervals']) for x in audit),
      'max_depth':max([x['max_depth'] for x in audit] or [0]),
      'unresolved_temporary_assumptions':unresolved,'crossing_scope_pairs':crossing,
      'suspicious_zero_scope_groups':suspicious_zero,
      'lines_inside_one_or_more_scopes':sum(
          sum(1 for row in x['active_scopes_by_line'] if row['active']) for x in audit),
      'literal_step_text_preserved':True,'non_document_parts_preserved':True,
      'sample_inserted':False,'groups':audit,
    }
    args.audit.parent.mkdir(parents=True,exist_ok=True)
    args.audit.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    if unresolved or crossing or suspicious_zero:
        bad=[{'first_anchor':x['first_anchor'],
              'unresolved':x['scope_meta']['unresolved'],
              'crossing':x['scope_meta']['crossing']} for x in audit
             if x['scope_meta']['unresolved'] or x['scope_meta']['crossing']]
        print(json.dumps({'completeness_failure':bad},ensure_ascii=False))
        raise ValueError(f'Fitch completeness failure unresolved={unresolved} crossing={crossing} suspicious_zero={len(suspicious_zero)}')

    outxml=ET.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
    args.output.parent.mkdir(parents=True,exist_ok=True)
    tmp=args.output.with_suffix(args.output.suffix+'.tmp')
    with ZipFile(args.input) as zin,ZipFile(tmp,'w') as zout:
        zout.comment=zin.comment
        for m in zin.infolist():
            zout.writestr(copy(m),outxml if m.filename=='word/document.xml' else zin.read(m.filename))
    with ZipFile(args.input) as a,ZipFile(tmp) as b:
        if b.testzip() is not None:raise ValueError('corrupt output')
        if a.namelist()!=b.namelist():raise ValueError('package membership changed')
        for n in a.namelist():
            if n!='word/document.xml' and a.read(n)!=b.read(n):
                raise ValueError(f'unexpected package change {n}')
    os.replace(tmp,args.output)
    report['output']=str(args.output)
    report['output_sha256']=hashlib.sha256(args.output.read_bytes()).hexdigest()
    args.audit.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:v for k,v in report.items() if k!='groups'},ensure_ascii=False))

if __name__=='__main__':main()
