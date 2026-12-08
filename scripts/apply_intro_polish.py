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
def patch(path):
    path=Path(path)
    payload=json.loads((ROOT/'review/intro-polish.json').read_text(encoding='utf-8'))
    assert payload.get('scope')=='intro',payload.get('scope')
    data=payload['records']
    ids={r['id'] for r in data}
    candidates={r['para_id']:r['new_text'] for r in json.loads((ROOT/'review/intro-word-candidates.json').read_text(encoding='utf-8'))}
    with ZipFile(path) as z:old=z.read(DOC)
    root,prior=pars(old);assert ids<=prior.keys(),ids-prior.keys()
    # The introduction hierarchy can move during TOC/layout rebuilding.
    # Scope membership is therefore taken from the curated intro ledger, while
    # identity is enforced by the stable paragraph IDs themselves.
    body=list(root.find(W+'body'))
    present={p.get(W14+'paraId') for p in body}
    assert ids<=present,('missing introduction paragraphs',sorted(ids-present))
    loc=source_paragraphs(old,ids);changes=[];skipped=[];expected={}
    math='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
    for r in data:
        k=r['id'];p=prior[k];t=plain(p);new=r['text']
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
        'style':'continuous concise explanatory discourse',
        'para_ids_preserved':True,
        'footnotes_bookmarks_fields_preserved':True
    },ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
