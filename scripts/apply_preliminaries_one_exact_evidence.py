#!/usr/bin/env python3
"""Migrate the verified M21 and D3 proof steps in Qabli One while preserving Word."""
from pathlib import Path
from zipfile import ZipFile
from copy import copy, deepcopy
from xml.etree import ElementTree as ET
from xml.sax.saxutils import escape, unescape
import hashlib,json,re
from apply_verified_edits import source_paragraphs
from remove_ai_prose_patterns import FULL,internal_status_cleanup,intro_prelim_conclusion_cleanup,direct_style_cleanup
from apply_explanatory_sections import pars,plain,splice,DOC,W,W14
ROOT=Path(__file__).resolve().parents[1]
LEGACY_NUMBERING=json.loads((ROOT/'review/book-renumbering-legacy-map.json').read_text(encoding='utf-8'))
LEGACY_PRELIMINARY=LEGACY_NUMBERING['series']['preliminary']
PROSE_REWRITE=json.loads((ROOT/'review/preliminaries-prose-rewrite.json').read_text(encoding='utf-8')).get('replacements',{})
SOURCE=ROOT/'source/r2.docx'
DIGEST='326899c9f7ae7e29626873a8daceaca2f9f4600cb5141f373e23a992204ffd02'

def compact(s):
    return re.sub(r'\s+','',s)

def canonical_preliminary_refs(value):
    digits=str.maketrans('0123456789','٠١٢٣٤٥٦٧٨٩')
    for old,new in LEGACY_PRELIMINARY.items():
        if not old.startswith('-'):
            continue
        n=str(abs(int(old))); ar_n=n.translate(digits)
        replacement=str(new).translate(digits)
        for token in (f'قبلي ناقص {n}',f'قبلي ناقص {ar_n}',f'قبلي {old}'):
            value=value.replace(token,f'قبلي {replacement}')
    return value

def prelim_cleanup(value):
    return direct_style_cleanup(
        intro_prelim_conclusion_cleanup(internal_status_cleanup(value)))

def normalized_spaces(value):
    return re.sub(r'\s+',' ',value).strip()

def anchored_text_equivalent(actual,target,pid=None):
    raw=[target,canonical_preliminary_refs(target)]
    if pid in FULL:
        raw.extend([FULL[pid],canonical_preliminary_refs(FULL[pid])])
    if pid in PROSE_REWRITE:
        raw.extend([PROSE_REWRITE[pid],canonical_preliminary_refs(PROSE_REWRITE[pid])])
    variants=[]
    for candidate in raw:
        for form in (candidate,prelim_cleanup(candidate)):
            if form not in variants:
                variants.append(form)
    actual_norm=normalized_spaces(actual)
    for candidate in variants:
        if actual_norm==normalized_spaces(candidate):
            return True
        m=re.fullmatch(r'[٠-٩0-9]+\s+(.+)',candidate)
        if m and actual_norm==normalized_spaces(m.group(1)):
            return True
    return False

def vals(xml,p):
    return [unescape(xml[a:b].decode('utf-8')) for a,b in p.runs]

def patch(path):
    path=Path(path)
    assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()==DIGEST
    data=json.loads((ROOT/'review/preliminaries-one-exact-evidence-migration.json').read_text(encoding='utf-8'))['records']
    ids={r['id'] for r in data}
    assert len(ids)==len(data)
    ledger_path=ROOT/'edits/approved.json'
    ledger=json.loads(ledger_path.read_text(encoding='utf-8'))
    by={e['para_id']:deepcopy(e) for e in ledger}
    with ZipFile(path) as z: current=z.read(DOC)
    with ZipFile(SOURCE) as z: source=z.read(DOC)
    root,prior=pars(current)
    loc=source_paragraphs(current,ids)
    src=source_paragraphs(source,ids)
    assert loc.keys()==ids and src.keys()==ids
    patches=[];updated=set()
    math='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
    m21={'5439BF61','466FE180','4D2ACF9B','7E6B3A8E','72B26433','40BAFA3A','601E6D18'}
    for r in data:
        pid=r['id']; p=prior[pid]; target=r['text']; current_text=plain(p)
        assert not list(p.iter(math+'oMath')) and not list(p.iter(W+'fldChar')) and not list(p.iter(W+'instrText')),pid
        if not anchored_text_equivalent(current_text,target,pid):
            assert compact(current_text)==compact(r['old']),(pid,'unexpected current text',current_text)
            cv=vals(current,loc[pid]); nz=[i for i,v in enumerate(cv) if v]; assert nz,pid
            first=nz[0]
            for i,(a,b) in enumerate(loc[pid].runs):
                new=escape(target if i==first else '').encode('utf-8')
                if current[a:b]!=new: patches.append((a,b,new))
            updated.add(pid)
        sv=vals(source,src[pid]); snz=[i for i,v in enumerate(sv) if v]; assert snz,pid
        first=snz[0]
        runs=[{'run':i+1,'old':v,'new':target if i==first else ''} for i,v in enumerate(sv)
              if v and v!=(target if i==first else '')]
        e=by.get(pid,{})
        evidence=list(dict.fromkeys([*(e.get('evidence') or []),
            'review/preliminaries-one-exact-evidence.md',
            'review/preliminaries-one-semantic-closure.md',
            ('formal/BookProofs.lean#WaslFasl.PreliminariesOneExactEvidence.m21_actual_four_role_forest'
             if pid in m21 else
             'formal/BookProofs.lean#WaslFasl.PreliminariesOneExactEvidence.d3_actual_eight_have_no_open_assumption')]))
        e.update({
            'locator':f"document:{src[pid].ordinal:05d}",
            'para_id':pid,
            'status':'approved',
            'kind':'proof_revision',
            'runs':runs,
            'evidence':evidence,
            'inference_effect':('استيعاب موارد الفرض المفتوح في عين شجرة الدليل وإحلال المآخذ السابقة'
                if pid in m21 else
                'إثبات استقلال مواد ت١ إلى ت٨ عن صلاح أسمائها بشواهد الاشتقاق الفعلية'),
            'dependent_review':'review/preliminaries-one-semantic-closure.md',
            'formatting_policy':'regular-proof-prose-v1'})
        by[pid]=e
    new=splice(current,patches)
    rr,ps=pars(new)
    assert list(prior)==list(ps)
    assert all(anchored_text_equivalent(plain(ps[r['id']]),r['text'],r['id']) for r in data)
    assert all(ET.tostring(p)==ET.tostring(ps[pid]) for pid,p in prior.items() if pid not in updated)
    for tag in (math+'oMath',W+'footnoteReference',W+'bookmarkStart',W+'bookmarkEnd',W+'sectPr',W+'fldChar',W+'instrText'):
        assert [ET.tostring(x) for x in root.iter(tag)]==[ET.tostring(x) for x in rr.iter(tag)],tag
    newledger=[];seen=set()
    for e in ledger:
        pid=e['para_id'];newledger.append(by[pid]);seen.add(pid)
    for pid in ids-seen:newledger.append(by[pid])
    if patches:
        tmp=path.with_suffix('.qabli-one-evidence.tmp')
        with ZipFile(path) as z,ZipFile(tmp,'w') as out:
            out.comment=z.comment
            for item in z.infolist():out.writestr(copy(item),new if item.filename==DOC else z.read(item.filename))
        with ZipFile(path) as z,ZipFile(tmp) as out:
            assert out.testzip() is None and z.namelist()==out.namelist()
            assert all(z.read(k)==out.read(k) for k in z.namelist() if k!=DOC)
        tmp.replace(path)
    ledger_path.write_text(json.dumps(newledger,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(f'Verified Qabli One exact evidence: {len(data)} anchored M21/D3 steps; preserved unrelated paragraphs and package parts.')
