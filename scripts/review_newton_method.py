"""Native exact reversible author-approved Newton comparison in the introduction."""
import json
from pathlib import Path
from lxml import etree as E
from review_differentiation_intro import W,A,unique,expected_intro
SOURCE=Path(__file__).resolve().parents[1]/'review/newton-method-comparison.json'
def load():return json.loads(SOURCE.read_text(encoding='utf-8'))
def apply(root,*,reverse=False):
    d=load();b=root.find(W+'body')
    found=[p for p in root.iter(W+'p') if p.get(A)==d['para_id']]
    if reverse and not found:return 0
    exact=expected_intro(root,d)
    if found:
        assert len(found)==1
        p=found[0];assert p.getparent() is b
        pair=(p.getprevious().get(A),p.getnext().get(A))
        if reverse:
            assert pair in ((d['after'],d['before']),(d['legacy_after'],d['legacy_before'])),pair
        else:assert pair==(d['after'],d['before']),pair
        assert E.tostring(p,method='c14n',exclusive=True)==E.tostring(exact,method='c14n',exclusive=True)
        if reverse:
            b.remove(p)
            return 1
        return 0
    after,before=unique(root,d['after']),unique(root,d['before'])
    assert after.getparent() is before.getparent() is b and after.getnext() is before
    after.addnext(exact)
    return 1
