"""One author-approved paragraph about the scope of the philosophical project."""
from pathlib import Path
from zipfile import ZipFile
from io import BytesIO
from copy import copy,deepcopy
from lxml import etree as E
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
TEXT_ID='{http://schemas.microsoft.com/office/word/2010/wordml}textId'
DOC='word/document.xml'
PID='76E6F011';AFTER='76E6F001';BEFORE='2BC5E913'
TEXT='ولعلي أفسر ضخامة هذا المشروع بأن المسألة الواحدة من مسائل الوجود، إذا استقصى المرء ما يتوقف عليه الحكم فيها، أفضت به إلى مسائل لم يكن يظن عند ابتداء البحث أنها من جملة مطلوبه. فقد كنت أنتهي في تحقيق بعض القضايا إلى أصل يحتج به الفيلسوف في غيرها أيضًا، وكان يلزمني حينئذ أن أفصل في أمر ذلك الأصل قبل أن أبني عليه نتيجة من نتائج الكتاب. ولو سلمت بمبادئ المذاهب على ما وجدتها مقررة عند أصحابها لضاق نطاق هذا العمل كثيرًا، غير أني كنت سأحمل إلى نتائجي إذ ذاك نفس الخلاف الذي أردت الفصل فيه.'
def apply(root,reverse=False):
    body=root.find(W+'body'); ps={p.get(A):p for p in body if p.get(A)}
    existing=ps.get(PID)
    if reverse and existing is None:return 0
    assert AFTER in ps and BEFORE in ps
    a,b=ps[AFTER],ps[BEFORE]
    ia,ib=body.index(a),body.index(b)
    if existing is not None:
        assert ib==ia+2 and body[ia+1] is existing
        assert ''.join(t.text or '' for t in existing.iter(W+'t'))==TEXT
        if not reverse:return 0
        body.remove(existing);return 1
    assert ib==ia+1
    p=E.Element(W+'p',attrib={A:PID,TEXT_ID:'77777777'})
    ppr=b.find(W+'pPr')
    if ppr is not None:p.append(deepcopy(ppr))
    tprev=next(t for t in b.iter(W+'t') if t.text)
    run=E.SubElement(p,W+'r')
    rpr=tprev.getparent().find(W+'rPr')
    if rpr is not None:run.append(deepcopy(rpr))
    E.SubElement(run,W+'t').text=TEXT
    body.insert(ib,p)
    return 1
def convert(src,reverse=False):
    with ZipFile(src) as z:
        root=E.fromstring(z.read(DOC)); original=E.tostring(root,method='c14n')
        count=apply(root,reverse)
        if not count:return None
        changed=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
        assert apply(root,not reverse)==count
        assert E.tostring(root,method='c14n')==original
        out=BytesIO()
        with ZipFile(out,'w') as f:
            f.comment=z.comment
            for it in z.infolist():f.writestr(copy(it),changed if it.filename==DOC else z.read(it.filename))
        out.seek(0);return out
