#!/usr/bin/env python3
"""Bold shared-row labels and their explanatory cells in the terminology table."""
from pathlib import Path
from zipfile import ZipFile
from copy import copy
from normalize_book_layout import W, RORDER, parse, serial, text, props, prop, content_signature

DOC='word/document.xml'

def cell_text(tc):
    return ' '.join(text(tc).split())

def document(raw):
    root=parse(raw)
    before=content_signature(root)
    targets=[]
    for tbl in root.iter(W+'tbl'):
        rows=tbl.findall(W+'tr')
        if not rows: continue
        head=rows[0].findall(W+'tc')
        if len(head)<4: continue
        labels=[cell_text(c) for c in head[:4]]
        if labels[:3]!=['العنصر','الباب الأول','الباب الثاني']: continue
        for row in rows[1:]:
            cells=row.findall(W+'tc')
            if len(cells)<4: continue
            if any(cell_text(c)=='مشتركة' for c in cells[1:3]):
                targets.append(row)
                for c in cells[1:4]:
                    for r in c.iter(W+'r'):
                        if not text(r).strip(): continue
                        rp=props(r,'rPr')
                        prop(rp,'b',RORDER,val='1')
                        prop(rp,'bCs',RORDER,val='1')
    assert len(targets)==5,('expected five مشتركة rows',len(targets))
    assert content_signature(root)==before
    out=serial(root)
    check=parse(out)
    seen=0
    for tbl in check.iter(W+'tbl'):
        rows=tbl.findall(W+'tr')
        if not rows: continue
        head=rows[0].findall(W+'tc')
        if len(head)<4 or [cell_text(c) for c in head[:3]]!=['العنصر','الباب الأول','الباب الثاني']: continue
        for row in rows[1:]:
            cells=row.findall(W+'tc')
            if len(cells)<4 or not any(cell_text(c)=='مشتركة' for c in cells[1:3]): continue
            seen+=1
            for c in cells[1:4]:
                runs=[r for r in c.iter(W+'r') if text(r).strip()]
                assert runs
                for r in runs:
                    rp=r.find(W+'rPr'); assert rp is not None
                    b=rp.find(W+'b'); bc=rp.find(W+'bCs')
                    assert b is not None and b.get(W+'val')=='1'
                    assert bc is not None and bc.get(W+'val')=='1'
    assert seen==5
    return out

def patch(path):
    path=Path(path);tmp=path.with_suffix('.shared-bold.tmp')
    with ZipFile(path) as zin:
        old=zin.read(DOC);new=document(old);assert document(new)==new
        with ZipFile(tmp,'w') as zout:
            zout.comment=zin.comment
            for item in zin.infolist():
                zout.writestr(copy(item),new if item.filename==DOC else zin.read(item.filename))
    with ZipFile(path) as a,ZipFile(tmp) as b:
        assert b.testzip() is None and a.namelist()==b.namelist()
        assert all(a.read(k)==b.read(k) for k in a.namelist() if k!=DOC)
    tmp.replace(path)
    print('Verified bold مشتركة cells and adjacent explanatory text in five terminology rows.')

if __name__=='__main__':
    import sys
    patch(Path(sys.argv[1]) if len(sys.argv)>1 else Path('edits/r2-reviewed.docx'))
