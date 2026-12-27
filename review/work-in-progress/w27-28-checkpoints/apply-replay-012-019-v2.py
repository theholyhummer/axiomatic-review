#!/usr/bin/env python3
"""Scoped W27–28 selected-row patch. No main changes. Apply only after semantic and detector gates."""
import argparse,base64,gzip,hashlib,html,json,re,zipfile,copy,io,sys
from pathlib import Path
from xml.sax.saxutils import escape

def sha(b): return hashlib.sha256(b).hexdigest()
def pm(raw,a):
    m=list(re.finditer(rb'<w:p\b[^>]*w14:paraId="'+a.encode()+rb'"[^>]*>.*?</w:p>',raw,re.S))
    assert len(m)==1,(a,len(m))
    return m[0]
def rows(raw):
    return list(re.finditer(rb'<w:tr>.*?</w:tr>',raw,re.S))
def cells(raw):
    return list(re.finditer(rb'<w:tc>.*?</w:tc>',raw,re.S))
def scope_row(raw,a):
    m=pm(raw,a);i=raw.rfind(b'<w:tr>',0,m.start());j=raw.find(b'</w:tr>',m.end())+len(b'</w:tr>')
    assert i>=0 and j>m.end() and raw.find(b'</w:tr>',i,m.start())<0,a
    return i,j,raw[i:j]
def rail_depth(row,a):
    cs=cells(row)
    assert a.encode() in cs[-1].group()
    for c in cs[:-1]:
        assert b'w14:paraId' not in c.group(),a
        assert b'<w:right w:val="single"' in c.group(),a
    return len(cs)-1
def span(c,n,width):
    assert re.search(rb'<w:tcW w:w="\d+" w:type="dxa"/>',c)
    c=re.sub(rb'<w:tcW w:w="\d+" w:type="dxa"/>',f'<w:tcW w:w="{width}" w:type="dxa"/>'.encode(),c,count=1)
    if n==1:
        c=re.sub(rb'<w:gridSpan w:val="\d+"/>',b'',c,count=1)
    elif b'<w:gridSpan' in c:
        c=re.sub(rb'<w:gridSpan w:val="\d+"/>',f'<w:gridSpan w:val="{n}"/>'.encode(),c,count=1)
    else:
        key=f'<w:tcW w:w="{width}" w:type="dxa"/>'.encode()
        c=c.replace(key,key+f'<w:gridSpan w:val="{n}"/>'.encode(),1)
    return c
def marker(c,on,marker_template):
    pat=rb'<w:bottom w:val="(?:nil|single)"[^>]*/>'
    assert re.search(pat,c),c[:100]
    return re.sub(pat,marker_template if on else b'<w:bottom w:val="nil"/>',c,count=1)
def geom012(raw,by_step,edits):
    first=pm(raw,by_step[52]);last=pm(raw,by_step[62]);p69=pm(raw,by_step[69])
    start=raw.rfind(b'<w:tbl>',0,first.start());end=raw.find(b'</w:tbl>',last.end())+len(b'</w:tbl>')
    assert start>=0 and end>last.end()
    tab=raw[start:end];tail=raw[end:p69.start()]
    assert re.findall(rb'w14:paraId="([A-F0-9]+)"',tab)==[by_step[n].encode() for n in range(52,63)]
    ps=list(re.finditer(rb'<w:p(?:\s[^>]*)?>.*?</w:p>',tail,re.S));assert len(ps)==6
    assert b''.join(x.group() for x in ps)==tail
    assert [re.search(rb'w14:paraId="([^"]+)"',q.group())[1].decode() for q in ps]==[by_step[n] for n in range(63,69)]
    rs=rows(tab);assert len(rs)==11
    newtab=tab
    for n,m in reversed(list(zip(range(52,63),rs))):
        row=m.group();cs=cells(row);body=cs[-1];bc=body.group();a=by_step[n]
        assert a.encode() in bc and all(b'w14:paraId' not in c.group() for c in cs[:-1])
        if n<=60:
            nb=span(bc,4,10466)
            nb=re.sub(rb'<w:bottom w:val="single"[^>]*/>',b'<w:bottom w:val="nil"/>',nb,count=1)
            nr=row[:cs[0].start()]+nb+row[body.end():]
        else:
            rail=cs[0].group();assert b'<w:right w:val="single"' in rail
            if n==61:
                btm=re.search(rb'<w:bottom w:val="single"[^>]*/>',cs[-2].group()).group()
                rail=re.sub(rb'<w:bottom w:val="nil"/>',btm,rail,count=1)
            nb=span(bc,3,10226)
            nr=row[:cs[0].start()]+rail+nb+row[body.end():]
            if n==62:template=nr
        newtab=newtab[:m.start()]+nr+newtab[m.end():]
    srcp=pm(template,by_step[62]).group()
    extended=b''.join(template.replace(srcp,q.group(),1) for q in ps)
    oldgroup=tab+tail;newgroup=newtab[:-len(b'</w:tbl>')]+extended+b'</w:tbl>'
    edits.append({'anchor':by_step[52],'kind':'table-and-six-paragraphs','old':oldgroup.decode(),'new':newgroup.decode(),'old_sha256':sha(oldgroup),'new_sha256':sha(newgroup)})
    return raw[:start]+newgroup+raw[p69.start():]
def geom015(raw,by_step,edits):
    first=pm(raw,by_step[37]);last=pm(raw,by_step[48])
    start=raw.rfind(b'<w:tbl>',0,first.start());end=raw.find(b'</w:tbl>',last.end())+len(b'</w:tbl>')
    tab=raw[start:end];rs=rows(tab)
    assert len(rs)==12 and re.findall(rb'w14:paraId="([A-F0-9]+)"',tab)==[by_step[n].encode() for n in range(37,49)]
    olddepth={37:1,38:1,39:1,40:2,41:2,42:2,43:2,44:2,45:2,46:2,47:1,48:1}
    newdepth={37:1,38:1,39:2,40:2,41:2,42:2,43:1,44:1,45:1,46:0,47:1,48:1}
    inner_template=cells(rs[3].group())[1].group()
    btm=re.search(rb'<w:bottom w:val="single"[^>]*/>',cells(rs[0].group())[0].group()).group()
    assert b'w14:paraId' not in inner_template
    newtab=tab
    for n,m in reversed(list(zip(range(37,49),rs))):
        row=m.group();cs=cells(row);a=by_step[n];assert rail_depth(row,a)==olddepth[n],n
        d=newdepth[n];parts=[]
        if d>=1:parts.append(marker(cs[0].group(),n in (37,47),btm))
        if d==2:
            rail=cs[1].group() if olddepth[n]==2 else inner_template
            parts.append(marker(rail,n in (39,42),btm))
        body=span(cs[-1].group(),3-d,10466-d*240)
        body=marker(body,n in (37,39,42,47),btm);parts.append(body)
        nr=row[:cs[0].start()]+b''.join(parts)+row[cs[-1].end():]
        assert rail_depth(nr,a)==d
        newtab=newtab[:m.start()]+nr+newtab[m.end():]
    edits.append({'anchor':by_step[37],'kind':'table-geometry','old':tab.decode(),'new':newtab.decode(),'old_sha256':sha(tab),'new_sha256':sha(newtab)})
    return raw[:start]+newtab+raw[end:]
def apply(raw,manifest,chosen=None,allow_rebase=False):
    before=raw
    if not allow_rebase:assert sha(raw)==manifest['base_xml_sha256'],'baseline XML mismatch'
    allrows=manifest['rows'];R=[r for r in allrows if chosen is None or r['anchor'] in chosen]
    if chosen is not None:assert set(chosen)=={r['anchor'] for r in R},'unknown anchor'
    b12={int(re.match(r'^\d+',r['new'])[0]):r['anchor'] for r in R if r.get('batch')=='012' and re.match(r'^\d+',r['new'])}
    b15={int(re.match(r'^\d+',r['new'])[0]):r['anchor'] for r in R if r.get('geometry') and r.get('batch')!='012' and re.match(r'^\d+',r['new'])}
    if b12:assert set(range(50,71))==set(b12),'012 geometry and proof atomic group'
    if b15:assert set(range(37,50))==set(b15),'015 geometry and proof atomic group'
    edits=[]
    for r in R:
        a=r['anchor'];m=pm(raw,a);old=m.group()
        assert b'footnoteReference' not in old and b':oMath' not in old and b'<w:hyperlink' not in old,a
        ts=list(re.finditer(rb'<w:t\b[^<>]*?/>|(?P<open><w:t\b[^<>]*>)(?P<text>.*?)</w:t>',old,re.S))
        vals=[html.unescape(t['text'].decode()) if t['text'] is not None else '' for t in ts]
        assert vals==r['old_slots'] and sha(''.join(vals).encode())==r['old_sha256'],a
        assert len(ts)==len(r['new_slots']) and sha(''.join(r['new_slots']).encode())==r['new_sha256'],a
        new=old
        for t,v in reversed(list(zip(ts,r['new_slots']))):
            if t['text'] is None:
                assert v=='',a
                continue
            new=new[:t.start('text')]+escape(v).encode()+new[t.end('text'):]
        if new!=old:
            edits.append({'anchor':a,'kind':'paragraph','old':old.decode(),'new':new.decode(),'old_sha256':sha(old),'new_sha256':sha(new)})
            raw=raw[:m.start()]+new+raw[m.end():]
    if b12:raw=geom012(raw,b12,edits)
    if b15:raw=geom015(raw,b15,edits)
    checks=[]
    for r in R:
        a=r['anchor'];m=pm(raw,a);p=m.group()
        text=''.join(html.unescape(v.decode()) for v in re.findall(rb'<w:t(?:\s[^>]*)?>(.*?)</w:t>',p,re.S))
        assert sha(text.encode())==r['new_sha256'],a
        g=r.get('geometry')
        if g:
            i=raw.rfind(b'<w:tr>',0,m.start())
            j=raw.find(b'</w:tr>',m.end())
            # root-level p outside any table is allowed; in-table root requires no rail.
            if i>=0 and raw.find(b'</w:tr>',i,m.start())<0 and j>=m.end():
                depth=rail_depth(raw[i:j+len(b'</w:tr>')],a)
            else:depth=0
            assert depth==g['depth'],(a,depth,g)
            checks.append({'anchor':a,'depth':depth,'expected':g['depth']})
    inv=raw
    for e in reversed(edits):
        old=e['old'].encode();new=e['new'].encode();assert inv.count(new)==1,e['anchor'];inv=inv.replace(new,old,1)
    assert inv==before,'inverse XML mismatch'
    return raw,{'format':'anchored_raw_ooxml_reversible_v1','part':'word/document.xml','base_xml_sha256':sha(before),'candidate_xml_sha256':sha(raw),'edits':edits,'geometry':checks,'inverse_exact':True,'anchors':len(R)}
def main():
    p=argparse.ArgumentParser()
    p.add_argument('--base',required=True);p.add_argument('--manifest',required=True);p.add_argument('--out');p.add_argument('--report');p.add_argument('--anchors')
    p.add_argument('--allow-rebase',action='store_true');p.add_argument('--verify-only',action='store_true')
    a=p.parse_args();m=json.loads(Path(a.manifest).read_text())
    chosen=set(Path(a.anchors).read_text().split()) if a.anchors else None
    with zipfile.ZipFile(a.base) as z:
        raw,report=apply(z.read('word/document.xml'),m,chosen,a.allow_rebase)
        report['base_sha256']=sha(Path(a.base).read_bytes())
        if not a.verify_only:
            assert a.out and a.report
            with zipfile.ZipFile(a.out,'w') as w:
                w.comment=z.comment
                for i in z.infolist():w.writestr(copy.copy(i),raw if i.filename=='word/document.xml' else z.read(i.filename))
            with zipfile.ZipFile(a.out) as w:assert all(w.read(i)==z.read(i) for i in z.namelist() if i!='word/document.xml')
            report['candidate_sha256']=sha(Path(a.out).read_bytes());report['all_other_parts_exact']=True
            Path(a.report).write_text(json.dumps(report,ensure_ascii=False,separators=(',',':')))
        print(json.dumps({k:v for k,v in report.items() if k!='edits'},ensure_ascii=False))
if __name__=='__main__':main()
