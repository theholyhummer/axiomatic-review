"""Author-requested uniform Arabic chapter labels and RTL/LTR list alignment."""
from lxml import etree as E
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
OLD=['القبليات (الباب 0)','.I','الأسس والمبادئ (الباب 1)','.II','المبرهنات (الباب 2)','.III',
     'التناقضات الناشئة عن فرض العلة (الباب الثالث)','.IV','الملحق الجدلي في الإلزامات ومباحث النبوة','.V','الأخلاق (الباب الرابع)','.VI']
NEW=['القبليات (الباب صفر)','I.','الأسس والمبادئ (الباب الأول)','II.','المبرهنات (الباب الثاني)','III.',
     'التناقضات الناشئة عن فرض العلة (الباب الثالث)','IV.','الملحق الجدلي: الإلزامات ومباحث النبوة','V.','الأخلاق (الباب الرابع)','VI.']
IDS=[f'700B50{i:02X}' for i in range(5,17)]
def paras(root):
    hits={p.get(A):p for p in root.iter(W+'p') if p.get(A) in IDS}
    assert set(hits)==set(IDS)
    p=[hits[k] for k in IDS]
    tbl=next(q for q in p[0].iterancestors(W+'tbl'))
    assert list(tbl.iter(W+'p'))==p
    return p
def state(root):
    p=paras(root);texts=[];align=[]
    for i,q in enumerate(p):
        ts=list(q.iter(W+'t'));assert len(ts)==1 and ts[0].text
        assert q.find(W+'pPr/'+W+'bidi').get(W+'val')==str(int(i%2==0))
        texts.append(ts[0].text);align.append(q.find(W+'pPr/'+W+'jc').get(W+'val'))
    if texts==OLD and align==['right']*12:return p,False
    if texts==NEW and align==['start','center']*6:return p,True
    raise ValueError(('unexpected partial title-list state',texts,align))
def verify(root):return int(state(root)[1])
def apply(root,*,reverse=False):
    p,new=state(root)
    if new!=reverse:return 0
    for i,q in enumerate(p):
        q.find('.//'+W+'t').text=(OLD if reverse else NEW)[i]
        q.find(W+'pPr/'+W+'jc').set(W+'val','right' if reverse else ('start' if i%2==0 else 'center'))
    assert verify(root)==int(not reverse)
    return 1
