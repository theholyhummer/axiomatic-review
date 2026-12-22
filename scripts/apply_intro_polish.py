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
DIGIT_TRANS=str.maketrans("0123456789","٠١٢٣٤٥٦٧٨٩")
FOLD_DIGITS=str.maketrans("٠١٢٣٤٥٦٧٨٩۰۱۲۳۴۵۶۷۸۹","01234567890123456789")
def ar(value):return str(value).translate(DIGIT_TRANS)
def norm_label(token):
    s=(token or '').translate(FOLD_DIGITS).replace('٫','.').replace('،','.').replace(',','.').replace('−','-').replace('ـ','').strip()
    m=re.fullmatch(r'ناقص\s*([0-9]+)',s)
    if m:return '-'+m.group(1)
    if s=='الانتقال':return 'transition'
    return re.sub(r'\s+','',s)
ROOT=Path(__file__).resolve().parents[1]
def compact(s):return re.sub(r'\s+','',s)
REF_PATTERNS=[
    re.compile(r'\bقبلي\s+(?:حجية\s+المنطق|الانتقال|(?:ناقص\s*)?[٠-٩۰-۹0-9]+(?:[٫.]?[٠-٩۰-۹0-9]+)?)\b'),
    re.compile(r'\b(?:القضية|قضية)\s+[٠-٩۰-۹0-9]+(?:[٫.]?[٠-٩۰-۹0-9]+)?\b'),
    re.compile(r'\b(?:الوصل|وصل)\s+[٠-٩۰-۹0-9]+(?:[٫.]?[٠-٩۰-۹0-9]+)?\b'),
    re.compile(r'\b(?:الوصلان|الوصلين)\s+[٠-٩۰-۹0-9]+(?:[٫.]?[٠-٩۰-۹0-9]+)?(?:\s*(?:و|،)\s*[٠-٩۰-۹0-9]+(?:[٫.]?[٠-٩۰-۹0-9]+)?)*'),
    re.compile(r'\bالوصول\s+(?:من\s+)?[٠-٩۰-۹0-9]+(?:[٫.]?[٠-٩۰-۹0-9]+)?(?:\s*(?:الى|إلى|و|،|-|–)\s*[٠-٩۰-۹0-9]+(?:[٫.]?[٠-٩۰-۹0-9]+)?)*'),
    re.compile(r'\b(?:الإلزام|الالزام|إلزام)\s+[٠-٩۰-۹0-9]+\b'),
    re.compile(r'\bالباب\s+[٠-٩۰-۹0-9]+(?:[٫.]?[٠-٩۰-۹0-9]+)?\b'),
]
def has_reference(s):
    return any(r.search(s) for r in REF_PATTERNS)
def reference_atoms(text):
    out=[]
    for rg in REF_PATTERNS:
        for m in rg.finditer(text or ''):
            out.append(m.group(0))
    return tuple(out)
def canonicalize_old_intro(s):
    s=(s or '').strip()
    mapping=json.loads((ROOT/'review/book-renumbering-legacy-map.json').read_text(encoding='utf-8'))
    assert mapping.get('source_commit')=='eef8ba04018fc91efffd45a73b396568b81dc9f2'
    full=[
      ('preliminary',re.compile(r'قبلي\s*(?P<label>ناقص\s*[0-9٠-٩۰-۹]+|الانتقال|[-−ـ]?\s*[0-9٠-٩۰-۹]+(?:[.,،٫][0-9٠-٩۰-۹]+)?)')),
      ('proposition',re.compile(r'(?:القضي[ةه]|قضي[ةه])\s*(?P<label>[-−ـ]?\s*[0-9٠-٩۰-۹]+(?:[.,،٫][0-9٠-٩۰-۹]+)?)')),
      ('connection',re.compile(r'(?:الوصل|وصل)\s*(?:/\s*(?:المبرهنة|المبرهنه|مبرهنة|مبرهنه)\s*)?(?P<label>[-−ـ]?\s*[0-9٠-٩۰-۹]+(?:[.,،٫][0-9٠-٩۰-۹]+)?)')),
      ('dialectical_obligation',re.compile(r'(?:إلزام|الزام|الإلزام|الالزام)\s*(?P<label>[0-9٠-٩۰-۹]+)')),
    ]
    for kind,rg in full:
        mp=mapping['series'][kind]
        def repl(m,mp=mp):
            old=norm_label(m.group('label'))
            if old not in mp:return m.group(0)
            a,b=m.span('label');a-=m.start();b-=m.start()
            return m.group(0)[:a]+ar(mp[old])+m.group(0)[b:]
        s=rg.sub(repl,s)
    pn=r'(?:ناقص\s*[0-9٠-٩۰-۹]+|[-−]?[0-9٠-٩۰-۹]+(?:[.,،٫][0-9٠-٩۰-۹]+)?)'
    sep=r'(?:\s*(?:و|أو|او|إلى|الى|حتى|[-–—]|،|,)\s*)'
    numrg=re.compile(r'ناقص\s*[0-9٠-٩۰-۹]+|(?<![0-9٠-٩۰-۹])[-−]\s*[0-9٠-٩۰-۹]+|[0-9٠-٩۰-۹]+(?:[.,،٫][0-9٠-٩۰-۹]+)?')
    for kind,rg in [
      ('connection',re.compile(rf'(?:الوصول|الوصلين|الوصلان)\s+(?:من\s+)?(?P<body>{pn}(?:{sep}{pn})+)')),
      ('proposition',re.compile(rf'(?:القضايا|قضايا|القضيتين|القضيتان)\s+(?:من\s+)?(?P<body>{pn}(?:{sep}{pn})+)')),
    ]:
        mp=mapping['series'][kind]
        def repl_plural(m,mp=mp):
            body=m.group('body');out=[];pos=0
            for nm in numrg.finditer(body):
                out.append(body[pos:nm.start()])
                old=norm_label(nm.group())
                out.append(ar(mp[old]) if old in mp else nm.group())
                pos=nm.end()
            out.append(body[pos:])
            a,b=m.span('body');a-=m.start();b-=m.start()
            return m.group(0)[:a]+''.join(out)+m.group(0)[b:]
        s=rg.sub(repl_plural,s)
    # Advance the old chapter 3 before mapping historical chapter 2.5 so the new 3 is not remapped twice.
    s=re.sub(r'(?:الباب|باب)\s+(?:الثالث|٣|3)(?![0-9٠-٩])',
             lambda m:('الباب ' if m.group().startswith('الباب') else 'باب ')+'الرابع',s)
    s=re.sub(r'(?:الباب|باب)\s+(?:الثاني\s+ونصف|[٢2]\s*ونصف|[٢2]\s*[.,٫]\s*[٥5])',
             lambda m:('الباب ' if m.group().startswith('الباب') else 'باب ')+'الثالث',s)
    contextual_cleanup=[
      (r'سنوضح هذا بعد قليل حين ننظر للفلسفة الإسلامية','تظهر هذه الجهة عند النظر في الفلسفة الإسلامية'),
      (r'سنوضح هذافي الباب الثالث','تفصل هذه الجهة في الباب الثالث'),
      (r'وهذا سنوضح كثير منه في قسم الأطروحات الجديدة في المقدمة','ويظهر كثير من ذلك في قسم الأطروحات الجديدة في المقدمة'),
      (r'وهذا يبين','فتظهر'),
      (r'سنوضح هناك سبب تسميته بهذا','وتبين هناك علة هذه التسمية'),
      (r'سنناقش المنطق الضّبابي','يدخل المنطق الضّبابي في البحث'),
      (r'سنوضح في الوصل ([٠-٩۰-۹0-9]+(?:[٫.]?[٠-٩۰-۹0-9]+)?)',r'ويثبت الوصل \1'),
      (r'سنوضح هذا أكثر في قسم الأنماط بشكل تفصيلي من نفس هذا القسم','ويفصل ذلك في قسم الأنماط من هذا القسم'),
      (r'كما سنوضح في الأطروحة السابعة','وفق التفصيل في الأطروحة السابعة'),
      (r'سنوضح هذا في الأطروحة القادمة','ويفصل هذا في الأطروحة التالية'),
      (r'كما سنبين هناك','ويظهر ذلك هناك'),
      (r'وكذلك سنبين القول','ويبين البحث كذلك أن القول'),
      (r'كما سيتبين في البناء نفسه','بحسب البناء نفسه'),
      (r'سنبين هذا في تنبيه قضية ([٠-٩۰-۹0-9]+) القسم الثاني الأخير',r'ويفصل هذا تنبيه القضية \1 في القسم الثاني الأخير'),
      (r'^بعبارة أخرى،\s*',''),
      (r'بمعنى سنبين هل هي تضيف أو تغير من متجه البرهان نفسه أو تضيف عليه','والاختبار هو مقدار ما تضيفه الاعتراضات أو تغيره في متجه البرهان'),
      (r'\bلا شك أن\s*',''),
    ]
    for pat,replacement in contextual_cleanup:
        s=re.sub(pat,replacement,s)
    s=re.sub(r'\s+([،؛:.؟])',r'\1',s)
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
    working=old
    present=set(reference_atoms(old))
    for x in sentences(current):
        xrefs=set(reference_atoms(x))
        if xrefs:
            missing=xrefs-present
            if missing:
                novel.append(x)
                working+=' '+x
                present|=xrefs
            continue
        if not redundant_sentence(x,working):
            novel.append(x)
            working+=' '+x
    return (old if not novel else old+' '+' '.join(novel)),len(novel)
def patch(path):
    path=Path(path)
    from review_intro_drop_cap import restore_for_prose_file
    restore_for_prose_file(path)
    payload=json.loads((ROOT/'review/intro-polish.json').read_text(encoding='utf-8'))
    assert payload.get('scope')=='intro',payload.get('scope')
    data=payload['records']
    reference_plan=json.loads((ROOT/'review/intro-reference-plan.json').read_text(encoding='utf-8'))
    assert reference_plan.get('scope')=='intro_reference_plan'
    plan_by_id={r['id']:r for r in reference_plan['records']}
    assert set(plan_by_id)=={r['id'] for r in data}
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
        k=r['id'];p=prior[k];t=plain(p);new,added=merge_old_and_current(r.get('source',''),plan_by_id[k].get('text',''));novel_sentence_count+=added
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
        'style':'canonical merged original introduction with independently frozen canonical reference plan',
        'old_source_references_canonicalized_in_reviewed_text':True,
        'canonical_merged_text_applied_directly':True,
        'reference_plan':'review/intro-reference-plan.json',
        'current_novel_sentences_appended':novel_sentence_count,
        'para_ids_preserved':True,
        'footnotes_bookmarks_fields_preserved':True
    },ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
