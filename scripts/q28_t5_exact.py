"""Scoped exact Q28 T5 definition header. Apply after stock prose/V2, never to an unmapped phase."""
from hashlib import sha256
from apply_verified_edits import source_paragraphs

P='0ACF4413'
Q28='231D8F82'
Q29='1F9F2BB2'
T4='1C3DD2DE'
T6='4C7353EF'
OLD_PREFIX='ت5* التعريف بلا مستند سابقً وسيثبت بالخلف: '
NEW_PREFIX='ت5* تعريف مستحدث: '
OLD_FULL='ت5* التعريف بلا مستند سابقً وسيثبت بالخلف: التناقض القضوي هو تقابل إثبات وسلب على محل تعيين في رتبة القضية ولو كان ذهنياً، وإثباته: لنفرض تناقضاً قضوياً بلا محل تعيين في القضية، (هذا هو فرض الخلف لنقيض المطلوب) فإما أن يكون في القضية ما يثبت وينفى أو لا يكون، (حصر). فإن كان في القضية ما يثبت وينفى فقد ثبت المحل، وإن لم يكن لم توجد صورة قضوية للتقابل يجتمع تناقضٌ قضوي ولا تناقضٌ قضوي (وهذا يخالف ت3 وم1).'
NEW_FULL='ت5* تعريف مستحدث: التناقض القضوي هو تقابل إثبات وسلب على محل تعيين في رتبة القضية ولو كان ذهنياً، وإثباته: لنفرض تناقضاً قضوياً بلا محل تعيين في القضية، (هذا هو فرض الخلف لنقيض المطلوب) فإما أن يكون في القضية ما يثبت وينفى أو لا يكون، (حصر). فإن كان في القضية ما يثبت وينفى فقد ثبت المحل، وإن لم يكن لم توجد صورة قضوية للتقابل يجتمع تناقضٌ قضوي ولا تناقضٌ قضوي (وهذا يخالف ت3 وم1).'
PROOF_TAIL_SHA='2331c15306387691f9bc54188ce727fa54c9a58f6ea6a3e7dd1487ffb87878d6'

def patch_q28_t5(xml):
    """Return revised XML, optional direct-style report row, and exact-scope status."""
    p=source_paragraphs(xml,{P,Q28,Q29,T4,T6})
    if set(p)!={P,Q28,Q29,T4,T6} or not p[Q28].ordinal<p[T4].ordinal<p[P].ordinal<p[T6].ordinal<p[Q29].ordinal or len(p[P].runs)!=1:
        raise ValueError('Q28 T5 missing, reordered, or not one native text run')
    b,e=p[P].runs[0]
    raw=xml[b:e]
    before=OLD_FULL.encode(); after=NEW_FULL.encode()
    p0=OLD_PREFIX.encode(); p1=NEW_PREFIX.encode()
    suffix=before[len(p0):]
    if not before.startswith(p0) or not after.startswith(p1) or suffix!=after[len(p1):] or sha256(suffix).hexdigest()!=PROOF_TAIL_SHA:
        raise ValueError('Q28 T5 exact authored proof lock differs')
    if raw==after:
        return xml,None,{'anchor':P,'state':'already_exact','proof_tail_sha256':PROOF_TAIL_SHA}
    if raw!=before:
        raise ValueError('Q28 T5 row is not the approved post-cleanup source or edited row')
    revised=xml[:b]+p1+xml[b+len(p0):]
    if revised[b:b+len(after)]!=after or revised[:b]+p0+revised[b+len(p1):]!=xml:
        raise ValueError('Q28 T5 prefix inverse reconstruction failed')
    row={'key':P,'para_id':P,'ordinal':p[P].ordinal,'kind':'direct_style_cleanup','old':OLD_FULL,'new':NEW_FULL,'policy':'exact-q28-t5-new-definition-header'}
    return revised,row,{'anchor':P,'state':'applied','proof_tail_sha256':PROOF_TAIL_SHA}
