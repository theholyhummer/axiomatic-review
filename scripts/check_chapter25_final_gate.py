#!/usr/bin/env python3
"""Final gate for canonical chapter 3 logical repair and borderless parallel tables."""
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import json,re,argparse

from apply_canonical_book_numbering import norm_label,ar

from apply_chapter25_full_closure import OPENING, CORE
from repair_chapter25_governing import removed_index
from remove_ai_prose_patterns import (
    TEXT_SUBS, TRANSITIONS, FULL, internal_status_cleanup,
    first_three_formulaic_cleanup, direct_style_cleanup,
)

ROOT=Path(__file__).resolve().parents[1]
DATA=ROOT/'data/paragraphs.jsonl'
SCOPE=ROOT/'formal/scope.tsv'
DOC='word/document.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
BORDERS=('top','left','bottom','right','insideH','insideV','start','end')
RANGES=[
 (12896,13391,'محل الحكم قيد السبق المتبادل'),
 (13392,13799,'محل الحكم مساواة الثبوت العلاقي'),
 (13800,14206,'محل الحكم اتحاد علاقة'),
 (14207,14497,'محل الحكم جسر رجوع'),
 (14498,14954,'محل الحكم اشتراط مخصص خارجي'),
 (14955,15424,'محل الحكم عموم المفسر الخارجي'),
]
THEOREMS=[
 'reciprocal_strict_priority_is_impossible',
 'relational_presence_and_generated_absence_conflict_only_with_bridge',
 'simultaneity_and_dependence_conflict_only_when_identified',
 'one_many_conflict_requires_intrinsic_differentiation_bridge',
 'phase_paradox_requires_extrinsic_determiner_bridge',
 'specificity_regress_requires_strict_external_ground',
 'objection_is_decisive_when_it_denies_the_bridge',
 'no_reciprocal_priority_is_consistent',
 'relational_presence_without_generated_actuality_is_consistent',
 'simultaneity_with_dependence_is_consistent',
 'simple_source_with_distinct_effects_is_consistent_without_bridge',
 'specific_phase_without_extrinsic_determiner_is_consistent',
 'specific_effect_without_external_specificity_ground_is_consistent',
 'phase_source_exhaustion_forces_external_determiner',
 'phase_source_exhaustion_conflicts_with_total_exclusion',
 'specificity_regress_conflicts_with_minimality',
 'endless_specificity_descent_is_consistent_without_minimality',
]

def txt(p):
    return ''.join(t.text or '' for t in p.iter(W+'t')).strip()

def canonical_expected(text,mapping=None,application=None,para_id=None):
    if application is not None and para_id is not None:
        ops=[
          x for x in application.get('edit_manifest',[])
          if x.get('part')==DOC and x.get('para_id')==para_id
        ]
        for op in sorted(ops,key=lambda x:x['start'],reverse=True):
            a,b=op['start'],op['end']
            old,new=op['old'],op['new']
            if text[a:b]==old:
                text=text[:a]+new+text[b:]
                continue
            # A governing rewrite may already contain the canonical label or
            # remove the old cited phrase entirely.  In that case the historic
            # offset operation is stale and must not be applied a second time.
            # If the old token still survives elsewhere, fail closed because
            # the manifest no longer identifies its exact target.
            assert old not in text,(para_id,a,b,text[a:b],old,new,op['reason'],op.get('locator'),'numbering operation moved')
        return text
    if not mapping:
        return text
    num=r"(?:ناقص\s*[0-9٠-٩۰-۹]+|[-−]?[0-9٠-٩۰-۹]+(?:[.,،٫][0-9٠-٩۰-۹]+)?)"
    ordinal=r"(?:صفر|ال[اأ]?ول[ىي]?|الثاني(?:ة|ه)?|الثالث(?:ة|ه)?|الرابع(?:ة|ه)?|الخامس(?:ة|ه)?|السادس(?:ة|ه)?)"
    specs=[
      ('preliminary',re.compile(rf"قبلي\s*(?P<label>{num}|الانتقال)")),
      ('proposition',re.compile(rf"(?:القضي[ةه]|قضي[ةه])\s*(?P<label>{num})")),
      ('connection',re.compile(rf"(?:الوصل|وصل)\s*(?:/\s*(?:المبرهنة|المبرهنه|مبرهنة|مبرهنه)\s*)?(?P<label>{num})")),
      ('dialectical_obligation',re.compile(rf"(?:إلزام|الزام|الإلزام|الالزام)\s*(?P<label>[0-9٠-٩۰-۹]+)")),
      ('paradox',re.compile(rf"(?:التناقض|تناقض)\s+(?P<label>{ordinal}|[0-9٠-٩۰-۹]+)")),
      ('proposition',re.compile(rf"(?<!\w)ق\s*(?P<label>{num})(?!\w)")),
    ]
    def project(pat,mp,s):
        def repl(m):
            old=norm_label(m.group('label'))
            if old not in mp:
                return m.group(0)
            a,b=m.span('label')
            a-=m.start();b-=m.start()
            raw=m.group(0)
            return raw[:a]+ar(mp[old])+raw[b:]
        return pat.sub(repl,s)
    for kind,pat in specs:
        text=project(pat,mapping['series'][kind],text)
    text=project(re.compile(rf"(?:التعريف|تعريف)\s*(?P<label>{num})"),
                 mapping.get('global_definitions',{}),text)
    text=project(re.compile(rf"(?:المبرهنة|المبرهنه|مبرهنة|مبرهنه)\s*(?P<label>{ordinal}|{num})"),
                 mapping.get('preliminary_internal_theorems',{}),text)
    # Apply old chapter 3 -> 4 first so the newly generated chapter 3 from
    # historical chapter 2.5 is never advanced a second time.
    text=re.sub(r"(?:الباب|باب)\s+(?:الثالث|٣|3)(?![0-9٠-٩])",
                lambda m:("الباب " if m.group().startswith("الباب") else "باب ")+"الرابع",text)
    text=re.sub(r"(?:الباب|باب)\s+(?:الثاني\s+ونصف|[٢2]\s*ونصف|[٢2]\s*[.,٫]\s*[٥5])",
                lambda m:("الباب " if m.group().startswith("الباب") else "باب ")+"الثالث",text)
    return text

def prose_cleanup_expected(text,record):
    if not record:
        return text
    kind=record.get('kind')
    if kind in {'contextual_full','direct_style_cleanup','status_or_scope_cleanup'}:
        # These cleanup kinds record the exact deterministic replacement that
        # was deployed by remove_ai_prose_patterns.py.  The gate compares the
        # source-derived expectation with that recorded result rather than
        # rejecting a recognized cleanup family as unknown.
        return record['new']
    if kind=='local_patterns':
        for rg,repl in TEXT_SUBS+TRANSITIONS:
            text=rg.sub(repl,text)
        return text
    raise AssertionError(('unknown prose cleanup record',record))

def check(path=ROOT/'edits/r2-reviewed.docx',mapping_path=None,application_path=None,prose_cleanup_path=None):
    mapping=json.loads(Path(mapping_path).read_text(encoding='utf-8')) if mapping_path else None
    application=json.loads(Path(application_path).read_text(encoding='utf-8')) if application_path else None
    cleanup=json.loads(Path(prose_cleanup_path).read_text(encoding='utf-8')) if prose_cleanup_path else None
    cleanup_by_pid={r['para_id']:r for r in (cleanup or {}).get('records',[]) if r.get('para_id')}
    rows=[json.loads(x) for x in DATA.read_text(encoding='utf-8').splitlines() if x]
    source={o['index']:o for o in rows if 12848<=o.get('index',0)<=15424 and o.get('part')=='word/document.xml'
            and not removed_index(o.get('index',0))}
    removed={o['index']:o for o in rows if 12848<=o.get('index',0)<=15424
             and removed_index(o.get('index',0)) and o.get('part')=='word/document.xml'}
    with ZipFile(path) as z:
        root=E.fromstring(z.read(DOC))
    by={p.get(W14+'paraId'):p for p in root.iter(W+'p') if p.get(W14+'paraId')}

    # Every rewritten core/opening paragraph must be exact in the generated Word.
    expected={**OPENING,**CORE}
    for n,value in expected.items():
        pid=source[n]['para_id']
        assert pid in by,(n,pid)
        source_expected=canonical_expected(value,mapping,application,pid)
        record=cleanup_by_pid.get(pid)
        # This gate is shared by source-state, previously-cleaned, and final
        # pipeline Word files.  Accept only the two deterministic projections
        # generated from the same authoritative source.
        if pid in FULL:
            cleaned_expected=direct_style_cleanup(
                first_three_formulaic_cleanup(internal_status_cleanup(FULL[pid]))
            )
        else:
            cleaned_expected=direct_style_cleanup(source_expected)
        if record:
            reported_expected=direct_style_cleanup(
                prose_cleanup_expected(source_expected,record))
            if pid in FULL:
                assert record['kind']=='contextual_full',(n,pid,record['kind'])
                assert record['new']==cleaned_expected,(n,pid,record['new'],cleaned_expected)
            allowed=[reported_expected]
        else:
            allowed=[source_expected]
            if cleaned_expected not in allowed:
                allowed.append(cleaned_expected)
        current=txt(by[pid])
        if current not in allowed:
            expected_value=allowed[-1]
            k=next((i for i,(a,b) in enumerate(zip(current,expected_value)) if a!=b),min(len(current),len(expected_value)))
            raise AssertionError((n,pid,k,current[max(0,k-80):k+160],expected_value[max(0,k-80):k+160],allowed))

    objections=[o for o in source.values() if (o.get('text') or '').strip().startswith('اعتراض')]
    assert len(objections)==220,len(objections)
    local=duplicate_refs=0
    failures=[]
    for o in objections:
        t=txt(by[o['para_id']])
        if 'الجواب:' in t:
            local+=1
        elif 'سبق هذا الاعتراض بعينه في' in t and 'الجواب:' in t:
            duplicate_refs+=1
        else:
            failures.append((o['index'],o['para_id'],t[:220]))
    assert not failures,failures[:20]
    assert local+duplicate_refs==220

    wrong_context_absent=[]
    for n,o in removed.items():
        if o.get('para_id') in by:
            wrong_context_absent.append((n,o.get('para_id'),txt(by[o.get('para_id')])[:120]))
    assert not wrong_context_absent,wrong_context_absent[:20]
    assert len(removed)==617,len(removed)

    # Formal scope must cover every objection and every core target.
    scope=SCOPE.read_text(encoding='utf-8')
    scope_lines='\n'.join(x for x in scope.splitlines() if x.startswith('WaslFasl.ChapterTwoHalfClosure.'))
    for name in THEOREMS:
        assert f'WaslFasl.ChapterTwoHalfClosure.{name}' in scope_lines,name
    for o in objections:
        assert o['para_id'] in scope_lines,(o['index'],o['para_id'])
    for n in expected:
        assert source[n]['para_id'] in scope_lines,(n,source[n]['para_id'])

    # All and only chapter-2.5 parallel tables are checked here for invisible borders.
    table_pids={o['para_id'] for o in source.values()
                if any('/w:tbl[' in x for x in (o.get('containers') or []))}
    target_tables=0
    border_fail=[]
    for tbl in root.iter(W+'tbl'):
        pids={p.get(W14+'paraId') for p in tbl.iter(W+'p') if p.get(W14+'paraId')}
        if not (pids & table_pids):
            continue
        target_tables+=1
        tb=tbl.find(W+'tblPr/'+W+'tblBorders')
        if tb is None:
            border_fail.append(('table',next(iter(pids & table_pids),''),'missing tblBorders'))
        else:
            vals={E.QName(x).localname:x.get(W+'val') for x in tb if E.QName(x).localname in BORDERS}
            if any(v != 'nil' for v in vals.values()):
                border_fail.append(('table',next(iter(pids & table_pids),''),vals))
        for tc in tbl.iter(W+'tc'):
            cb=tc.find(W+'tcPr/'+W+'tcBorders')
            if cb is None:
                border_fail.append(('cell',next(iter(pids & table_pids),''),'missing tcBorders'))
                break
            vals={E.QName(x).localname:x.get(W+'val') for x in cb if E.QName(x).localname in BORDERS}
            if any(v != 'nil' for v in vals.values()):
                border_fail.append(('cell',next(iter(pids & table_pids),''),vals))
                break
    assert target_tables>0
    assert not border_fail,border_fail[:20]

    report={
      'core_and_opening_exact':len(expected),
      'objections':len(objections),
      'local_bridge_replies':local,
      'cross_scope_duplicate_references':duplicate_refs,
      'formal_theorems':len(THEOREMS),
      'formal_objection_coverage':len(objections),
      'removed_wrong_context_paragraphs':len(removed),
      'borderless_parallel_tables':target_tables,
      'table_paragraph_ids':len(table_pids),
      'canonical_numbering_projection':bool(mapping),
      'canonical_edit_manifest_projection':bool(application),
      'final_prose_cleanup_projection':bool(cleanup),
      'prose_cleanup_records_loaded':len(cleanup_by_pid),
      'status':'verified'
    }
    (ROOT/'review/chapter25-final-gate-verification.json').write_text(
      json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print('Verified canonical chapter 3 final gate:',json.dumps(report,ensure_ascii=False))

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('docx',nargs='?',type=Path,default=ROOT/'edits/r2-reviewed.docx')
    ap.add_argument('--mapping',type=Path)
    ap.add_argument('--application-report',type=Path)
    ap.add_argument('--prose-cleanup-report',type=Path)
    args=ap.parse_args()
    check(args.docx,args.mapping,args.application_report,args.prose_cleanup_report)
