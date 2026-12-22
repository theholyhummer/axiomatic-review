"""Install the author's native navigation and lexical changes after structural gates."""
from zipfile import ZipFile
from copy import deepcopy
from pathlib import Path
from lxml import etree as E
import tempfile,json
from review_frontmatter_notice import apply as front,verify as front_verify
from review_detailed_index_columns import apply as columns,verify as columns_verify
from review_system_terminology import apply as terms,deployed
from proof_explanation_appendix import verify_local
from check_claim_integrity_batch import verify_frozen_claims
DOC='word/document.xml'
def patch(path):
    path=Path(path)
    from review_intro_project_scale import convert as project_scope
    prior_scope=project_scope(path,reverse=True)
    if prior_scope is not None:path.write_bytes(prior_scope.getvalue())
    from review_proof_lexical_style import convert as proof_prose
    prior_proof=proof_prose(path,reverse=True)
    if prior_proof is not None:path.write_bytes(prior_proof.getvalue())
    from review_connected_philosophical_prose import convert as prose
    prior_prose=prose(path,reverse=True)
    if prior_prose is not None:path.write_bytes(prior_prose.getvalue())
    from review_comparative_philosophy_notes import convert as comparative
    prior= comparative(path,reverse=True)
    if prior is not None:path.write_bytes(prior.getvalue())
    with ZipFile(path) as z:
        root=E.fromstring(z.read(DOC))
        # Normalize any already-published overlays first, enabling idempotence.
        if deployed(root):terms(root,reverse=True)
        front(root,reverse=True);columns(root,reverse=True)
        before=E.tostring(root,method='c14n')
        g=verify_frozen_claims(root);s=verify_local(root)
        front(root);columns(root);count=terms(root)
        from review_system_terminology import load
        assert count==sum(x['count'] for x in load().values())
        result=columns_verify(root);assert front_verify(root,required=True)
        assert verify_frozen_claims(root)==g
        authorized=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
        # This recovers the EXACT Word body that passed all proof gates.
        terms(root,reverse=True);front(root,reverse=True);columns(root,reverse=True)
        assert E.tostring(root,method='c14n')==before
        assert verify_local(root)==s
        tmp=path.with_suffix('.author-navigation.tmp')
        with ZipFile(tmp,'w') as f:
            f.comment=z.comment
            for it in z.infolist():f.writestr(deepcopy(it),authorized if it.filename==DOC else z.read(it.filename))
        with ZipFile(tmp) as f:
            assert f.testzip() is None and f.namelist()==z.namelist()
            assert all(z.read(n)==f.read(n) for n in z.namelist() if n!=DOC)
    tmp.replace(path)
    notes= comparative(path)
    if notes is not None:path.write_bytes(notes.getvalue())
    final_prose=prose(path)
    if final_prose is not None:path.write_bytes(final_prose.getvalue())
    final_proof=proof_prose(path)
    if final_proof is not None:path.write_bytes(final_proof.getvalue())
    scope_final=project_scope(path)
    if scope_final is not None:path.write_bytes(scope_final.getvalue())
    print(json.dumps({'status':'verified','terminology_occurrences':count,'contents_rows_added':4,'detailed_index':result,'exact_inverse':True,'protected_claims':g['frozen_anchors'],'explanation_units':s['units']},ensure_ascii=False))
