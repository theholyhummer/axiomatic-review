#!/usr/bin/env python3
"""Exercise the exact legacy front table and the native refresh pass."""
from lxml import etree as E
from apply_front_index import ENTRIES,para,run,link
from apply_arabic_layout import index
from apply_native_front_toc import pack, W,W14,CODE,TITLE,txt,LABELS
NS='xmlns:w="http://schemas.openxmlformats.org/wordprocessingml/2006/main" xmlns:w14="http://schemas.microsoft.com/office/word/2010/wordml" xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships"'
section='<w:sectPr><w:footerReference w:type="default" r:id="rIdRunningFooterBlank"/><w:pgSz w:w="11906" w:h="16838"/><w:pgMar w:top="720" w:bottom="1188" w:left="720" w:right="720" w:header="288" w:footer="288" w:gutter="0"/></w:sectPr>'
base=para(1,run('الفهرس الابتدائي'),new_page=True)+para(2,run('دليل أبواب الكتاب'))
for i,(_,key,label) in enumerate(ENTRIES[:-1],3):base+=para(i,link(key,label))
base+=para(len(ENTRIES)+2,link('Detailed','الفهرس التفصيلي'),section=section)
targets=''
for i,(pid,key,label) in enumerate(ENTRIES,1):
    targets+=f'<w:p w14:paraId="{pid}"><w:pPr/><w:bookmarkStart w:id="{i}" w:name="FrontIndex{key}"/>{run(label)}<w:bookmarkEnd w:id="{i}"/></w:p>'
raw=f'<w:document {NS}><w:body>{base}{targets}</w:body></w:document>'.encode()
legacy=index(raw)
pages={key:str(i*3+1) for i,(_,key,_) in enumerate(LABELS)}
def transform(data,cache):return pack(data,E.fromstring(data),cache)
def check(data):
    root=E.fromstring(data)
    assert not list(root.iter(W+'tbl'))
    assert sum((x.text or '').strip()==CODE.strip() for x in root.iter(W+'instrText'))==1
    assert len([x for x in root.iter(W+'instrText') if (x.text or '').strip().startswith('TC "')])==len(ENTRIES)-1
    assert len(list(root.iter(W+'sectPr')))==1
    assert txt(root.find(W+'body')[0])==TITLE
    assert len([x for x in root.iter(W+'hyperlink') if x.get(W+'anchor','').startswith('FrontIndex')])==len(ENTRIES)-1
for variant in [raw,legacy]:
    native=transform(variant,{})
    check(native)
    cached=transform(native,pages)
    check(cached)
    assert transform(cached,pages)==cached
    root=E.fromstring(cached)
    for i,(_,key,label) in enumerate(LABELS):
        assert txt(root.find(W+'body')[i+1])==label+pages[key]
print('Regression passed: legacy paragraph layout, deployed table layout, native cache refresh and idempotence.')
