#!/usr/bin/env python3
"""Apply editorial revisions only to independently anchored introduction paragraphs."""
from pathlib import Path
from zipfile import ZipFile
from copy import copy
from xml.sax.saxutils import escape
from xml.etree import ElementTree as ET
import json,re
from apply_explanatory_sections import pars,plain,splice,DOC,W,W14
from apply_verified_edits import source_paragraphs
ROOT=Path(__file__).resolve().parents[1]
def compact(s):return re.sub(r'\s+','',s)
REF_PATTERNS=[
    re.compile(r'\bقبلي\s+(?:حجية\s+المنطق|الانتقال|[٠-٩۰-۹0-9]+(?:[٫.]?[٠-٩۰-۹0-9]+)?)\b'),
    re.compile(r'\b(?:القضية|قضية)\s+[٠-٩۰-۹0-9]+(?:[٫.]?[٠-٩۰-۹0-9]+)?\b'),
    re.compile(r'\b(?:الوصل|وصل)\s+[٠-٩۰-۹0-9]+(?:[٫.]?[٠-٩۰-۹0-9]+)?\b'),
    re.compile(r'\b(?:الوصلان|الوصلين)\s+[٠-٩۰-۹0-9]+(?:[٫.]?[٠-٩۰-۹0-9]+)?(?:\s*(?:و|،)\s*[٠-٩۰-۹0-9]+(?:[٫.]?[٠-٩۰-۹0-9]+)?)*'),
    re.compile(r'\bالوصول\s+(?:من\s+)?[٠-٩۰-۹0-9]+(?:[٫.]?[٠-٩۰-۹0-9]+)?(?:\s*(?:الى|إلى|و|،|-|–)\s*[٠-٩۰-۹0-9]+(?:[٫.]?[٠-٩۰-۹0-9]+)?)*'),
    re.compile(r'\b(?:الإلزام|الالزام|إلزام)\s+[٠-٩۰-۹0-9]+\b'),
    re.compile(r'\bالباب\s+[٠-٩۰-۹0-9]+(?:[٫.]?[٠-٩۰-۹0-9]+)?\b'),
]
def has_reference(s):
    return any(r.search(s) for r in REF_PATTERNS)
def canonicalize_old_intro(s):
    s=(s or '').strip()
    for rg in REF_PATTERNS:s=rg.sub('',s)
    s=re.sub(r'\(\s*(?:؛|،|,|و|ثم|او|أو)?\s*\)','',s)
    s=re.sub(r'\s+([،؛:.؟])',r'\1',s)
    s=re.sub(r'([،؛])\s*([،؛])',r'\1',s)
    s=re.sub(r'\s{2,}',' ',s)
    return s.strip()
def words(s):
    s=re.sub(r'[\u064b-\u065f\u0670]','',s)
    s=s.replace('أ','ا').replace('إ','ا').replace('آ','ا').replace('ى','ي').replace('ة','ه')
    return [x for x in re.findall(r'[\u0600-\u06FFA-Za-z0-9]+',s) if len(x)>1]
def sentences(s):
    return [x.strip() for x in re.split(r'(?<=[.!؟])\s+',s.strip()) if x.strip()]
def redundant_sentence(candidate,old):
    cw=set(words(candidate))
    if not cw:return True
    nc=' '.join(words(candidate));no=' '.join(words(old))
    if nc and (nc in no or no in nc):return True
    for prior in sentences(old):
        pw=set(words(prior))
        if not pw:continue
        overlap=len(cw&pw)
        if overlap/max(1,len(cw))>=0.62:return True
        if overlap/max(1,len(cw|pw))>=0.45:return True
    return False
def merge_old_and_current(old,current):
    old=canonicalize_old_intro(old)
    current=(current or '').strip()
    if not old:return current,0
    novel=[]
    for x in sentences(current):
        if has_reference(x) or not redundant_sentence(x,old):
            novel.append(x)
    return (old if not novel else old+' '+' '.join(novel)),len(novel)
def patch(path):
    path=Path(path)
    payload=json.loads((ROOT/'review/intro-polish.json').read_text(encoding='utf-8'))
    assert payload.get('scope')=='intro',payload.get('scope')
    data=payload['records']
    ids={r['id'] for r in data}
    candidates={r['para_id']:r['new_text'] for r in json.loads((ROOT/'review/intro-word-candidates.json').read_text(encoding='utf-8'))}
    with ZipFile(path) as z:old=z.read(DOC)
    root,prior=pars(old);assert ids<=prior.keys(),ids-prior.keys()
    # The introduction hierarchy can move into nested Word structures
    # during TOC/layout rebuilding. Stable paragraph identity was already
    # checked against the complete parsed document above, so no direct-body
    # positional test is valid here.
    body=list(root.find(W+'body'))
    loc=source_paragraphs(old,ids);changes=[];skipped=[];expected={};novel_sentence_count=0
    math='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
    for r in data:
        k=r['id'];p=prior[k];t=plain(p);new,added=merge_old_and_current(r.get('source',''),r.get('text',''));novel_sentence_count+=added
        if t==new:expected[k]=new;continue
        if list(p.iter(math+'oMath')) or list(p.iter(W+'fldChar')) or list(p.iter(W+'instrText')):
            skipped.append((k,'math or field'));continue
        # Preserve bookmarks, note references, paragraph/list styles and all non-text XML.
        spans=loc[k].runs
        vals=[ET.fromstring(b'<t>'+old[a:b]+b'</t>').text or '' for a,b in spans]
        if compact(''.join(vals))!=compact(t) or not any(vals):
            skipped.append((k,'complex text runs'));continue
        # Apply the already-reviewed concise discourse wording even when a
        # later approved variant is currently present. The replacement is
        # paragraph-for-paragraph only: no paragraph is split, inserted, or
        # reordered, and all non-text XML remains intact.
        first=next(i for i,v in enumerate(vals) if v)
        for i,(a,b) in enumerate(spans):
            v=new if i==first else ''
            if vals[i]!=v:changes.append((a,b,escape(v).encode('utf-8')))
        expected[k]=new
    new=splice(old,changes);rr,ps=pars(new)
    assert list(ps)==list(prior)
    assert all(plain(ps[k])==v for k,v in expected.items())
    assert all(ET.tostring(p)==ET.tostring(ps[k]) for k,p in prior.items() if k not in expected)
    for tag in (math+'oMath',W+'footnoteReference',W+'bookmarkStart',W+'bookmarkEnd',W+'sectPr',W+'fldChar',W+'instrText'):
        assert [ET.tostring(x) for x in root.iter(tag)]==[ET.tostring(x) for x in rr.iter(tag)],tag
    if changes:
        tmp=path.with_suffix('.polish.tmp')
        with ZipFile(path) as z,ZipFile(tmp,'w') as out:
            out.comment=z.comment
            for item in z.infolist():out.writestr(copy(item),new if item.filename==DOC else z.read(item.filename))
        with ZipFile(path) as z,ZipFile(tmp) as out:
            assert out.testzip() is None and all(z.read(k)==out.read(k) for k in z.namelist() if k!=DOC)
        tmp.replace(path)
    print('Introduction discourse normalization:',len(expected),'paragraphs rewritten in place;',len(skipped),'complex paragraphs retained:',skipped)
    (ROOT/'review/intro-polish-verification.json').write_text(json.dumps({
        'matched':len(expected),
        'retained':skipped,
        'paragraph_splitting':False,
        'paragraph_reordering':False,
        'style':'original introduction merged with nonredundant current discourse and canonical current references',
        'old_source_preserved_except_legacy_references':True,
        'current_novel_sentences_appended':novel_sentence_count,
        'para_ids_preserved':True,
        'footnotes_bookmarks_fields_preserved':True
    },ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
