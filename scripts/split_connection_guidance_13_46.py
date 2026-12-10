#!/usr/bin/env python3
from zipfile import ZipFile
from lxml import etree as E
from pathlib import Path
from copy import copy,deepcopy
import argparse,json,hashlib

ROOT=Path(__file__).resolve().parents[1]
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
DOC='word/document.xml';FN='word/footnotes.xml'
OLD9=ROOT/'review/wasl-ten-explanatory-fitch.json'
M1=ROOT/'review/wasl-ten-to-twenty-explanatory.json'
M2=ROOT/'review/wasl-twenty-to-thirtyfive-explanatory.json'
MANIFEST=ROOT/'review/connection-guidance-13-46.json'
SECTIONS=ROOT/'data/sections.jsonl'
PARAS=ROOT/'data/paragraphs.jsonl'
MAP={'9':13,'10':14,'11':15,'12':16,'12.4':17,'12.5':18,'13':19,'14':20,'14.5':21,'14.7':22,'15':23,'16':24,'17':25,'18':26,'19':27,'20':28,'21':29,'21.5':30,'22':31,'23':32,'24':33,'25':34,'26':35,'27':36,'27.5':37,'28':38,'29':39,'30':40,'31':41,'31.5':42,'32':43,'33':44,'34':45,'35':46}

def fixed_pid(key):
    return f'{int(hashlib.sha256(key.encode("utf-8")).hexdigest()[:8],16)&0x7FFFFFFF:08X}'

def source_boundaries():
    sections=[json.loads(x) for x in SECTIONS.read_text(encoding='utf-8').splitlines() if x.strip()]
    starts={s['start'] for s in sections}
    anchors={}
    for line in PARAS.open(encoding='utf-8'):
        row=json.loads(line)
        if row['id'] in starts:anchors[row['id']]=row['para_id']
    out={}
    for i,s in enumerate(sections[:-1]):
        if s['kind']=='connection' and str(s['label']) in MAP:
            out[str(s['label'])]=(anchors[s['start']],anchors[sections[i+1]['start']])
    assert set(out)==set(MAP),(set(MAP)-set(out),set(out)-set(MAP))
    return out

def source_records():
    old9=json.loads(OLD9.read_text(encoding='utf-8'))
    r=[x for x in old9['sections'] if str(x['wasl'])=='9'][0]
    later=json.loads(M1.read_text(encoding='utf-8'))['sections']+json.loads(M2.read_text(encoding='utf-8'))['sections']
    return r,later

def old_ids():
    r,later=source_records();out={}
    base=int(r['id'],16)
    out['9']={r['id'],f'{base+1:08X}',r['clarification_title_id'],f'{base+2:08X}',f'{base+3:08X}'}
    for s in later:
        legacy=str(s['wasl']);tid=s['title_id'];bid=s['body_id']
        ctid=s.get('clarification_title_id') or f'{int(tid,16)+2:08X}'
        cbid=s.get('clarification_body_id') or f'{int(tid,16)+3:08X}'
        plen=len(s.get('prelude_paras') or [s.get('body','')])
        clen=len(s.get('clarification_paras') or []) or 3
        out[legacy]={tid,ctid,*[f'{int(bid,16)+j:08X}' for j in range(plen)],*[f'{int(cbid,16)+j:08X}' for j in range(clen)]}
    return out

def text(p):return ''.join(x.text or '' for x in p.iter(W+'t')).strip()
def byid(root):return {p.get(W14+'paraId'):p for p in root.iter(W+'p') if p.get(W14+'paraId')}

def replace_text(p,value):
    ts=list(p.iter(W+'t'));assert ts,(p.get(W14+'paraId'),text(p))
    ts[0].text=value
    for x in ts[1:]:x.text=''

def make_para_like(src,pid,value,heading):
    p=deepcopy(src);p.set(W14+'paraId',pid)
    pp=p.find(W+'pPr')
    if pp is None:pp=E.SubElement(p,W+'pPr')
    ps=pp.find(W+'pStyle')
    if ps is None:ps=E.SubElement(pp,W+'pStyle')
    ps.set(W+'val','Heading3' if heading else 'Normal')
    replace_text(p,value)
    for r in list(p.iter(W+'r')):
        if r.find(W+'footnoteReference') is not None:r.getparent().remove(r)
    return p

def add_footnote_ref(p,nid):
    r=E.SubElement(p,W+'r');rp=E.SubElement(r,W+'rPr')
    E.SubElement(rp,W+'rStyle',{W+'val':'FootnoteReference'});E.SubElement(rp,W+'rtl',{W+'val':'1'})
    E.SubElement(r,W+'footnoteReference',{W+'id':str(nid)})

def make_footnote(nid,pid,value):
    n=E.Element(W+'footnote',{W+'id':str(nid)})
    p=E.SubElement(n,W+'p',{W14+'paraId':pid,W14+'textId':'77777777'})
    pr=E.SubElement(p,W+'pPr')
    E.SubElement(pr,W+'pStyle',{W+'val':'FootnoteText'})
    E.SubElement(pr,W+'bidi',{W+'val':'1'})
    E.SubElement(pr,W+'jc',{W+'val':'right'})
    sp=E.SubElement(pr,W+'spacing');sp.set(W+'before','0');sp.set(W+'after','40');sp.set(W+'line','240');sp.set(W+'lineRule','auto')
    r0=E.SubElement(p,W+'r');rp0=E.SubElement(r0,W+'rPr');E.SubElement(rp0,W+'rStyle',{W+'val':'FootnoteReference'});E.SubElement(rp0,W+'rtl',{W+'val':'1'});E.SubElement(r0,W+'footnoteRef')
    r=E.SubElement(p,W+'r');rp=E.SubElement(r,W+'rPr');rf=E.SubElement(rp,W+'rFonts')
    for k in ('ascii','hAnsi','cs'):rf.set(W+k,'Traditional Arabic')
    E.SubElement(rp,W+'b',{W+'val':'0'});E.SubElement(rp,W+'bCs',{W+'val':'0'})
    E.SubElement(rp,W+'sz',{W+'val':'24'});E.SubElement(rp,W+'szCs',{W+'val':'24'});E.SubElement(rp,W+'rtl',{W+'val':'1'})
    t=E.SubElement(r,W+'t');t.text=value
    return n

def main():
    ap=argparse.ArgumentParser();ap.add_argument('input',type=Path);ap.add_argument('output',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
    manifest=json.loads(MANIFEST.read_text(encoding='utf-8'))
    selected={int(x['canonical']):x for x in manifest['items']}
    assert all(13<=n<=46 for n in selected)
    bounds=source_boundaries();legacy_ids=old_ids();r,later=source_records()
    with ZipFile(a.input) as z:
        root=E.fromstring(z.read(DOC),E.XMLParser(remove_blank_text=False,huge_tree=True))
        fnroot=E.fromstring(z.read(FN),E.XMLParser(remove_blank_text=False,huge_tree=True))
        body=root.find(W+'body');ids=byid(root)
        # Prefer the historical guidance templates when they still exist.
        # After a successful selective pass those paragraphs are intentionally
        # absent, so fall back to current Word paragraphs with the same semantic
        # styles.  This keeps the pass idempotent and avoids reviving deleted
        # patterned guidance merely to obtain run formatting.
        def pstyle(p):
            x=p.find(W+'pPr/'+W+'pStyle')
            return x.get(W+'val') if x is not None else None
        old_title=ids.get(r['id'])
        old_body=ids.get(f'{int(r["id"],16)+1:08X}')
        title_template=deepcopy(old_title or next(
            p for p in root.iter(W+'p')
            if pstyle(p)=='Heading3' and list(p.iter(W+'t'))))
        body_template=deepcopy(old_body or next(
            p for p in root.iter(W+'p')
            if pstyle(p)=='Normal' and list(p.iter(W+'t'))))
        # Remove prior native guidance notes from this pass.
        for old in list(fnroot.findall(W+'footnote')):
            oid=int(old.get(W+'id'))
            if (47100<=oid<47200) or (32100<=oid<32200):fnroot.remove(old)
        # Remove old patterned guidance and any previous selective guidance.
        generated={fixed_pid(f'connection-guidance:{n}:h') for n in range(13,47)}
        for item in manifest['items']:
            n=int(item['canonical'])
            generated.update(fixed_pid(f'connection-guidance:{n}:p:{i}') for i in range(1,len(item.get('paras',[]))+1))
        for pidv in set().union(*legacy_ids.values(),generated):
            p=ids.get(pidv)
            if p is None:continue
            parent=p.getparent()
            assert parent is body,(pidv,parent.tag)
            body.remove(p);ids.pop(pidv,None)
        used={p.get(W14+'paraId') for p in root.iter(W+'p') if p.get(W14+'paraId')}|{p.get(W14+'paraId') for p in fnroot.iter(W+'p') if p.get(W14+'paraId')}
        def direct_index_for_pid(value):
            for i,x in enumerate(body):
                if any(p.get(W14+'paraId')==value for p in x.iter(W+'p')):return i
            raise ValueError(('missing boundary',value))
        next_note=32100;records=[];footnotes=[]
        for legacy,canonical in MAP.items():
            item=selected.get(canonical);_,hi=bounds[legacy]
            if item is None:
                records.append({'legacy':legacy,'canonical':canonical,'selected':False,'boundary':hi})
                continue
            at=direct_index_for_pid(hi)
            hpid=fixed_pid(f'connection-guidance:{canonical}:h');assert hpid not in used;used.add(hpid)
            hp=make_para_like(title_template,hpid,item['title'],True);body.insert(at,hp);at+=1;ids[hpid]=hp
            ppids=[]
            for pi,value in enumerate(item.get('paras',[]),1):
                ppid=fixed_pid(f'connection-guidance:{canonical}:p:{pi}');assert ppid not in used;used.add(ppid)
                bp=make_para_like(body_template,ppid,value,False);body.insert(at,bp);at+=1;ids[ppid]=bp;ppids.append(ppid)
                for fi,ft in enumerate(item.get('footnotes',[]),1):
                    if int(ft.get('paragraph',0))!=pi:continue
                    assert next_note<32200
                    npid=fixed_pid(f'connection-guidance:{canonical}:note:{pi}:{fi}');assert npid not in used;used.add(npid)
                    add_footnote_ref(bp,next_note);fnroot.append(make_footnote(next_note,npid,ft['text']))
                    footnotes.append({'id':next_note,'para_id':npid,'anchor_pid':ppid,'canonical':canonical,'text':ft['text']});next_note+=1
            records.append({'legacy':legacy,'canonical':canonical,'selected':True,'title':item['title'],'heading_pid':hpid,'paragraph_pids':ppids,'boundary':hi})
        xml=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
        fnxml=E.tostring(fnroot,encoding='UTF-8',xml_declaration=True,standalone=True)
        with ZipFile(a.output,'w') as out:
            out.comment=z.comment
            for info in z.infolist():
                data=xml if info.filename==DOC else fnxml if info.filename==FN else z.read(info.filename)
                out.writestr(copy(info),data)
    with ZipFile(a.output) as z:assert z.testzip() is None
    report={'status':'selective_dynamic_guidance','canonical_connections':list(range(13,47)),'connection_count':34,
      'guidance_connections':sum(x['selected'] for x in records),'signal_connections':sum(x.get('selected') and str(x.get('title','')).startswith('إشارة') for x in records),
      'note_connections':sum(x.get('selected') and not str(x.get('title','')).startswith('إشارة') for x in records),
      'no_guidance_connections':sum(not x['selected'] for x in records),
      'guidance_paragraphs':sum(len(x.get('paragraph_pids',[])) for x in records),'native_footnotes':len(footnotes),
      'selection':{str(x['canonical']):x.get('title') for x in records if x['selected']},'records':records,'footnotes':footnotes,
      'sha256':hashlib.sha256(a.output.read_bytes()).hexdigest()}
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:v for k,v in report.items() if k not in {'records','footnotes'}},ensure_ascii=False))
if __name__=='__main__':main()
