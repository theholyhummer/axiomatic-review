#!/usr/bin/env python3
"""Author-requested fourth-chapter terminology column and dialectical note.
Only the anchored opening terminology table and its following note may change."""
from pathlib import Path
from copy import deepcopy, copy
from zipfile import ZipFile
from lxml import etree as E
import argparse, re, json
from apply_w35_proof_signal import verify as check_w35_signal
from normalize_book_layout import RORDER, prop, props
from proof_explanation_appendix import TITLE, DESCRIPTION, find_contents, verify_archive, published_description

W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
DOC='word/document.xml'
HEADER='58D60CBD'
NEW_BASE=0x76ED1000
NOTE_ID='76ED1FFF'
PROOF_SIGNAL_ROW_SOURCE=Path(__file__).resolve().parents[1]/'review/preliminaries-proof-signals.json'

def proof_signal_values():
    vals=json.loads(PROOF_SIGNAL_ROW_SOURCE.read_text(encoding='utf-8'))['front_row']
    assert len(vals)==4 and vals[:2]==['إشارة - برهان','القضايا ٠–٣٠']
    assert vals[2]=='الوصل ٣٥، شرح القسم الرابع'
    assert vals[3]=='مستعملة في القبليات والقضايا ٠–٣٠ من الباب الأول، ولشرح القسم الرابع من الوصل ٣٥ في الباب الثاني. شرح فلسفي لمسلك البرهان الفعلي من داخل مواضع عمله خارج رتبة خطواته.'
    return vals[:3]+['غير مستعملة',vals[3]]
NOTE='ملحوظة: يشترك الباب الثالث والملحق الجدلي في النظر في لوازم الفروض المعينة على جهة الإلزام الداخلي، ويختص الباب الثالث باستخراج التناقض من اجتماع مواد الحزمة، والملحق ببيان ما يلزم عن مباني الخصم وما يمتنع اشتقاقه منها.'
FOURTH={
 '58D60CBD':'الباب الرابع',
 '0907AB2E':'مقدمات مستندة',
 '17C2C7ED':'مشترك',
 '469BAFA7':'بحسب الحاجة',
 '638AE162':'مشترك',
 '53F2132E':'لا تستعمل بهذا الاسم',
 '027FCBDE':'٤٧–٥٥',
 '787B6337':'بحسب الحاجة',
 '5246D71A':'بحسب الحاجة',
 '062C7C01':'مشتركة',
 '3E01C129':'مشتركة',
 '76EBF000':'غير مستعملة',
}
def txt(x): return ''.join(t.text or '' for t in x.iter(W+'t')).strip()
def ids(x): return [p.get(W14+'paraId') for p in x.iter(W+'p') if p.get(W14+'paraId')]
def pid(p): return p.get(W14+'paraId')
def is_terms(t): return HEADER in ids(t)
def terms(root):
    found=[t for t in root.iter(W+'tbl') if is_terms(t)]
    assert len(found)==1,('terminology table',len(found))
    return found[0]
def set_text(p,value):
    assert not list(p.iter(M+'oMath'))
    assert not any(p.iter(W+'footnoteReference')) and not any(p.iter(W+'fldChar'))
    ts=list(p.iter(W+'t')); assert ts
    ts[0].text=value
    for t in ts[1:]: t.text=''
def apply_proof_rank(cells):
    assert len(cells)==5
    for cell,val in zip(cells[1:],proof_signal_values()[1:]):
        if txt(cell)!=val: set_text(first_p(cell),val)

def first_p(cell):
    pp=cell.findall(W+'p'); assert len(pp)==1,ids(cell); return pp[0]
def weight(p,bold):
    for r in p.iter(W+'r'):
        rp=r.find(W+'rPr')
        if rp is None: rp=E.Element(W+'rPr');r.insert(0,rp)
        for tag in ('b','bCs'):
            x=rp.find(W+tag)
            if x is None: x=E.SubElement(rp,W+tag)
            x.set(W+'val','1' if bold else '0')
def fourth_value(row):
    cells=row.findall(W+'tc')
    k=pid(first_p(cells[0]))
    label=txt(cells[0])
    if label=='إشارة - برهان':return 'غير مستعملة'
    if k in FOURTH:return FOURTH[k]
    shared=txt(cells[2])
    assert shared in ('مشترك','مشتركة','موجودة بحسب الحاجة','بحسب الحاجة'),(k,label,shared)
    return shared
def set_width(cell,width):
    pr=cell.find(W+'tcPr')
    assert pr is not None
    w=pr.find(W+'tcW')
    if w is None: w=E.Element(W+'tcW');pr.insert(0,w)
    w.set(W+'type','dxa');w.set(W+'w',str(width))
def terms_weights(t,apply=False):
    counts={'bold_cells':0,'regular_cells':0}
    for i,row in enumerate(t.findall(W+'tr')):
        for j,cell in enumerate(row.findall(W+'tc')):
            want='1' if i==0 or j==0 else '0'
            counts['bold_cells' if want=='1' else 'regular_cells']+=1
            for run in (r for r in cell.iter(W+'r') if txt(r)):
                rp=props(run,'rPr') if apply else run.find(W+'rPr')
                assert rp is not None
                for tag in ('b','bCs'):
                    before=[v.get(W+'val') for v in rp.findall(W+tag)]
                    if before!=[want]:
                        assert apply, ('terms weight',i,j,tag,before)
                        prop(rp,tag,RORDER,val=want)
    return counts


def check(root):
    archived=find_contents(root.find(W+'body')) is not None
    want=proof_signal_values()
    if archived: want[0],want[-1]=TITLE,published_description(root.find(W+'body'))
    t=terms(root);rows=t.findall(W+'tr')
    assert len(rows)>=11
    assert all(len(r.findall(W+'tc'))==5 for r in rows)
    header=[txt(c) for c in rows[0].findall(W+'tc')]
    assert header[:4]==['العنصر','الباب الأول','الباب الثاني','الباب الرابع'],header
    grid=t.find(W+'tblGrid')
    assert grid is not None and len(grid.findall(W+'gridCol'))==5
    widths=[int(x.get(W+'w')) for x in grid.findall(W+'gridCol')]
    assert all(w>0 for w in widths)
    for i,row in enumerate(rows):
        cells=row.findall(W+'tc')
        assert pid(first_p(cells[3]))==f'{NEW_BASE+i:08X}'
        assert txt(cells[3])==fourth_value(row),(i,txt(cells[3]),fourth_value(row))
        if txt(cells[0])==want[0]:
            assert [txt(c) for c in cells]==want
            assert [pid(first_p(c)) for c in cells]==['76EBF000','76EBF001','76EBF002','76ED100C','76EBF003']
        for c,w in zip(cells,widths):
            tcw=c.find(W+'tcPr/'+W+'tcW')
            assert tcw is not None and int(tcw.get(W+'w'))==w
    n=t.getnext()
    assert n is not None and n.tag==W+'p' and pid(n)==NOTE_ID and txt(n)==NOTE
    all_ids=ids(root);assert len(all_ids)==len(set(all_ids))
    if archived: verify_archive(root)
    else: check_w35_signal(root)
    return {'status':'verified','rows':len(rows),'columns':5,'note':NOTE,'column_widths_twips':widths,**terms_weights(t)}
def expand(root):
    t=terms(root); rows=t.findall(W+'tr'); body=t.getparent()
    assert body.tag==W+'body'
    if len(rows[0].findall(W+'tc'))==5:
        for row in rows:
            cells=row.findall(W+'tc')
            if txt(cells[0])=='إشارة - برهان':
                apply_proof_rank(cells)
        terms_weights(t,apply=True)
        return check(root)
    assert all(len(r.findall(W+'tc'))==4 for r in rows)
    head=[txt(c) for c in rows[0].findall(W+'tc')]
    assert head[:3]==['العنصر','الباب الأول','الباب الثاني'],head
    old_ids=set(ids(root))
    assert NOTE_ID not in old_ids and not any(f'{NEW_BASE+i:08X}' in old_ids for i in range(len(rows)))
    outside=[E.tostring(x,with_tail=False) for x in body if x is not t]
    original_math=[E.tostring(x,with_tail=False) for x in root.iter(M+'oMath')]
    original_sections=[E.tostring(x,with_tail=False) for x in root.iter(W+'sectPr')]
    old_table_ids=ids(t)
    grid=t.find(W+'tblGrid'); assert grid is not None
    old_cols=grid.findall(W+'gridCol');assert len(old_cols)==4
    total=sum(int(c.get(W+'w')) for c in old_cols)
    widths=[round(total*x/100) for x in (15,13,13,13)]
    widths.append(total-sum(widths))
    for x in list(grid):grid.remove(x)
    for w in widths:E.SubElement(grid,W+'gridCol',{W+'w':str(w)})
    for i,row in enumerate(rows):
        cells=row.findall(W+'tc');value=fourth_value(row);k=pid(first_p(cells[0]))
        new=deepcopy(cells[2]);p=first_p(new)
        p.set(W14+'paraId',f'{NEW_BASE+i:08X}');p.set(W14+'textId','77777777')
        assert not any(new.iter(W+'bookmarkStart')) and not any(new.iter(W+'bookmarkEnd'))
        set_text(p,value);weight(p,i==0)
        row.insert(row.index(cells[3]),new)
        if txt(cells[0])=='إشارة - برهان':
            apply_proof_rank(row.findall(W+'tc'))
        if k=='027FCBDE':
            set_text(first_p(cells[2]),'٠–٤٦')
            set_text(first_p(cells[3]),'نتيجة برهانية في البابين الثاني والرابع. يعين رقم الوصل والقسم والخطوة عند الاستناد من نطاق آخر.')
        if k=='5246D71A':
            set_text(first_p(cells[3]),'لازمة تتبع الوصل. يعين رقم الوصل والفصل وخطوة الإثبات عند الاستناد من موضع آخر.')
        for c,w in zip(row.findall(W+'tc'),widths):set_width(c,w)
    # Use the book's ordinary paragraph typography without inheriting cell geometry.
    note=deepcopy(first_p(rows[-1].findall(W+'tc')[-1]))
    note.set(W14+'paraId',NOTE_ID);note.set(W14+'textId','77777777')
    for ch in list(note):
        if ch.tag not in (W+'pPr',W+'r'):note.remove(ch)
    pp=note.find(W+'pPr')
    if pp is None:pp=E.Element(W+'pPr');note.insert(0,pp)
    for tag in ('pStyle','pBdr','tabs','ind','keepNext','pageBreakBefore','sectPr'):
        for x in pp.findall(W+tag):pp.remove(x)
    E.SubElement(pp,W+'pStyle',{W+'val':'Normal'})
    for tag,val in [('bidi','1'),('jc','center')]:
        x=pp.find(W+tag)
        if x is None:x=E.SubElement(pp,W+tag)
        x.set(W+'val',val)
    set_text(note,NOTE);weight(note,False)
    body.insert(body.index(t)+1,note)
    assert outside==[E.tostring(x,with_tail=False) for x in body if x is not t and x is not note]
    assert old_table_ids==[x for x in ids(t) if x in old_ids]
    assert original_math==[E.tostring(x,with_tail=False) for x in root.iter(M+'oMath')]
    assert original_sections==[E.tostring(x,with_tail=False) for x in root.iter(W+'sectPr')]
    terms_weights(t,apply=True)
    return check(root)
def main():
    ap=argparse.ArgumentParser();ap.add_argument('docx',type=Path);ap.add_argument('--check',action='store_true');ap.add_argument('--report',type=Path);a=ap.parse_args()
    tmp=a.docx.with_suffix('.terms.tmp')
    with ZipFile(a.docx) as z:
        root=E.fromstring(z.read(DOC),E.XMLParser(huge_tree=True,remove_blank_text=False))
        report=check(root) if a.check else expand(root)
        if not a.check:
            new=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
            with ZipFile(tmp,'w') as out:
                out.comment=z.comment
                for item in z.infolist():out.writestr(copy(item),new if item.filename==DOC else z.read(item.filename))
            with ZipFile(tmp) as out:
                assert out.testzip() is None and out.namelist()==z.namelist()
                assert all(out.read(k)==z.read(k) for k in z.namelist() if k!=DOC)
    if not a.check:tmp.replace(a.docx)
    if a.report:a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(report,ensure_ascii=False))
if __name__=='__main__':main()
