#!/usr/bin/env python3
from normalize_book_layout import document,parse,W,W14,style,text
NS='xmlns:w="http://schemas.openxmlformats.org/wordprocessingml/2006/main" xmlns:w14="http://schemas.microsoft.com/office/word/2010/wordml"'
def p(k,t,st='Normal',bold='0'):
    return f'<w:p w14:paraId="{k}"><w:pPr><w:pStyle w:val="{st}"/></w:pPr><w:r><w:rPr><w:b w:val="{bold}"/><w:bCs w:val="{bold}"/></w:rPr><w:t>{t}</w:t></w:r></w:p>'
def row(k,label):
    return '<w:tr>'+''.join('<w:tc>'+p(f'{int(k,16)+i:08X}',t)+'</w:tc>' for i,t in enumerate([label,'مشتركة','مشتركة','بيان']) )+'</w:tr>'
tbl='<w:tbl>'+row('3E01C129','إشارة')+row('76E01000','إشارة - توضيح')+row('76E01010','تمهيد')+'</w:tbl>'
raw=('<w:document '+NS+'><w:body>'+tbl+p('72E7700E','القبليات','Heading3')+p('10000001','قبلي 4','Heading3')+p('10000002','اعتراض أ: عنوان الاعتراض. '+('بيان طويل '*30),'Heading3','1')+p('76E30002','ملحوظات في رتبة البحث','Heading3','1')+p('10000003','إشارة - توضيح','Heading3','1')+'</w:body></w:document>').encode()
out,_=document(raw,{})
assert document(out,{})[0]==out
ps={p.get(W14+'paraId'):p for p in parse(out).iter(W+'p')}
def weight(k,v):
    for tag in ('b','bCs'):
        assert ps[k].find(W+'r/'+W+'rPr/'+W+tag).get(W+'val')==v,k
for k in ('3E01C129','76E01000','76E01010'):weight(k,'1')
for k in ('76E01001','76E01002','76E01003','76E01011'):weight(k,'0')
for k in ('10000002','76E30002'):
    assert style(ps[k])=='Normal'
    weight(k,'0')
assert style(ps['10000003'])=='Heading3'
assert ' - ' in text(ps['10000003'])
print('Verified terminology label weight and proof-local objection typography, including long objections and reserved separators.')
