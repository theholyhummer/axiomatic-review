#!/usr/bin/env python3
from normalize_book_layout import document,parse,W,W14,style,text
NS='xmlns:w="http://schemas.openxmlformats.org/wordprocessingml/2006/main" xmlns:w14="http://schemas.microsoft.com/office/word/2010/wordml"'
def p(k,t,st='Heading3'):
    return f'<w:p w14:paraId="{k}"><w:pPr><w:pStyle w:val="{st}"/></w:pPr><w:r><w:rPr><w:b/><w:bCs/></w:rPr><w:t>{t}</w:t></w:r></w:p>'
raw=('<w:document '+NS+'><w:body>'+p('72E7700E','القبليات')+p('10000001','قبلي 4')+p('76E50001','عنوان القبلي')+p('10000002','المبرهنة ٧')+p('76E20001','صحة القياس وتمام جدول أشكاله')+p('10000003','المبرهنة ٨')+p('76E40001','استيفاء المطلوب')+p('10000004','المبرهنة ٩')+p('10000005','عنوان داخلي قديم')+p('10000006','تمهيد')+'</w:body></w:document>').encode()
out,_=document(raw,{})
assert document(out,{})[0]==out
ps={p.get(W14+'paraId'):p for p in parse(out).iter(W+'p')}
for k in ['10000002','76E20001','10000003','76E40001','10000004','10000005']:
    q=ps[k]
    assert style(q)=='Normal',k
    for tag in ['b','bCs']:
        assert q.find(W+'r/'+W+'rPr/'+W+tag).get(W+'val')=='0'
for k in ['10000001','76E50001','10000006']:assert style(ps[k])=='Heading3',k
print('Verified proof-local theorem numbers and titles Normal, no bold in either script, independent unit headings preserved.')
