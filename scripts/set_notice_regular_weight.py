#!/usr/bin/env python3
"""Force the requested notice heading to regular weight without changing its heading role."""
from pathlib import Path
from zipfile import ZipFile
from copy import copy
from normalize_book_layout import W,W14,RORDER,props,prop,parse,serial,text,content_signature
DOC='word/document.xml'
TARGET='500C5808'
def document(raw):
    root=parse(raw);before=content_signature(root)
    hits=[p for p in root.iter(W+'p') if p.get(W14+'paraId')==TARGET]
    assert len(hits)==1,(TARGET,len(hits))
    p=hits[0]
    assert ' '.join(text(p).split())=='تنبيه هام'
    st=p.find(W+'pPr/'+W+'pStyle')
    assert st is not None and st.get(W+'val')=='Heading3'
    runs=[r for r in p.findall(W+'r') if text(r).strip()]
    assert runs
    for r in runs:
        rp=props(r,'rPr')
        prop(rp,'b',RORDER,val='0')
        prop(rp,'bCs',RORDER,val='0')
    assert content_signature(root)==before
    return serial(root)
def patch(path):
    path=Path(path);tmp=path.with_suffix('.notice-weight.tmp')
    with ZipFile(path) as zin:
        old=zin.read(DOC);new=document(old);assert document(new)==new
        with ZipFile(tmp,'w') as zout:
            zout.comment=zin.comment
            for item in zin.infolist():zout.writestr(copy(item),new if item.filename==DOC else zin.read(item.filename))
    with ZipFile(path) as a,ZipFile(tmp) as b:
        assert b.testzip() is None and a.namelist()==b.namelist()
        assert all(a.read(k)==b.read(k) for k in a.namelist() if k!=DOC)
    tmp.replace(path)
    print('Verified requested notice regular weight at',TARGET)
if __name__=='__main__':
    import sys
    patch(Path(sys.argv[1]) if len(sys.argv)>1 else Path('edits/r2-reviewed.docx'))
