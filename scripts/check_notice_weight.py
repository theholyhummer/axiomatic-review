#!/usr/bin/env python3
from pathlib import Path
from zipfile import ZipFile
from xml.etree import ElementTree as ET
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
def check(path):
    with ZipFile(path) as z:root=ET.fromstring(z.read('word/document.xml'))
    found=[p for p in root.iter(W+'p') if p.get(W14+'paraId')=='500C5808']
    assert len(found)==1,('expected target notice',len(found))
    p=found[0]
    value=' '.join(''.join(t.text or '' for t in p.iter(W+'t')).split())
    assert value=='تنبيه هام',value
    st=p.find(W+'pPr/'+W+'pStyle');assert st is not None and st.get(W+'val')=='Heading3'
    text_runs=[r for r in p.findall(W+'r') if ''.join(t.text or '' for t in r.iter(W+'t')).strip()]
    assert text_runs
    for r in text_runs:
        rp=r.find(W+'rPr');assert rp is not None
        b=rp.find(W+'b');bc=rp.find(W+'bCs')
        assert b is not None and b.get(W+'val')=='0'
        assert bc is not None and bc.get(W+'val')=='0'
    print('Verified regular-weight تنبيه هام with Heading3 preserved')
if __name__=='__main__':
    import sys
    check(Path(sys.argv[1]) if len(sys.argv)>1 else Path('edits/r2-reviewed.docx'))
