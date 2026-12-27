#!/usr/bin/env python3
"""Independent 020 proof patch: all law-bearing, no m14/t16/actor-exclusion. Apply after both model/source gates."""
import argparse,base64,gzip,hashlib,html,io,json,re,zipfile,copy,sys
from pathlib import Path
from xml.sax.saxutils import escape
sys.dont_write_bytecode=True
import importlib.util
def loadhelpers(path):
    spec=importlib.util.spec_from_file_location("scoped_v2",path);mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod);return mod
def apply_law(raw,m,H):
    before=raw;edits=[];R=m['rows'];sha=H.sha
    assert len(R)==21
    for r in R:
        a=r['anchor'];p=H.pm(raw,a);old=p.group()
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
        edits.append({'anchor':a,'kind':'paragraph','old':old.decode(),'new':new.decode(),'old_sha256':sha(old),'new_sha256':sha(new)})
        raw=raw[:p.start()]+new+raw[p.end():]
    _,_,template=H.scope_row(raw,'44FA77DD')
    inner=H.cells(template)[1].group();assert b'w14:paraId' not in inner
    mark=re.search(rb'<w:bottom w:val="single"[^>]*/>',inner).group()
    checks=[]
    for r in R:
        g=r.get('geometry')
        if not g: continue
        a=r['anchor'];i,j,old=H.scope_row(raw,a);cs=H.cells(old);assert H.rail_depth(old,a)==1
        d=g['depth'];n=r['step'];parts=[]
        if d>=1:parts.append(H.marker(cs[0].group(),n==77,mark))
        if d==2:parts.append(H.marker(inner,n in (79,80),mark))
        body=H.span(cs[-1].group(),3-d,10466-d*240)
        body=H.marker(body,n in (77,79,80),mark);parts.append(body)
        new=old[:cs[0].start()]+b''.join(parts)+old[cs[-1].end():]
        assert H.rail_depth(new,a)==d
        if new!=old:
            edits.append({'anchor':a,'kind':'row-geometry','old':old.decode(),'new':new.decode(),'old_sha256':sha(old),'new_sha256':sha(new)})
            raw=raw[:i]+new+raw[j:]
        checks.append({'anchor':a,'step':n,'depth':d,'expected':g['depth']})
    for r in R:
        p=H.pm(raw,r['anchor']).group()
        text=''.join(html.unescape(v.decode()) for v in re.findall(rb'<w:t(?:\s[^>]*)?>(.*?)</w:t>',p,re.S))
        assert sha(text.encode())==r['new_sha256'],r['anchor']
        if r.get('geometry'):
            _,_,row=H.scope_row(raw,r['anchor']);assert H.rail_depth(row,r['anchor'])==r['geometry']['depth']
    inv=raw
    for e in reversed(edits):
        o=e['old'].encode();n=e['new'].encode();assert inv.count(n)==1,e['anchor'];inv=inv.replace(n,o,1)
    assert inv==before
    return raw,{'format':'anchored_raw_ooxml_reversible_v1','part':'word/document.xml','base_xml_sha256':sha(before),'candidate_xml_sha256':sha(raw),'anchors':len(R),'edits':edits,'geometry':checks,'inverse_exact':True}
def main():
    p=argparse.ArgumentParser();p.add_argument('--base',required=True);p.add_argument('--manifest',required=True);p.add_argument('--helpers',required=True);p.add_argument('--out');p.add_argument('--report');p.add_argument('--verify-only',action='store_true');a=p.parse_args()
    H=loadhelpers(a.helpers);m=json.loads(Path(a.manifest).read_text());sha=H.sha
    with zipfile.ZipFile(a.base) as z:
        raw,report=apply_law(z.read('word/document.xml'),m,H)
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
