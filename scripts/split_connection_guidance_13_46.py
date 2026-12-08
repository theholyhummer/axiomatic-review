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
SECTIONS=ROOT/'data/sections.jsonl'
PARAS=ROOT/'data/paragraphs.jsonl'
MAP={'9':13,'10':14,'11':15,'12':16,'12.4':17,'12.5':18,'13':19,'14':20,'14.5':21,'14.7':22,'15':23,'16':24,'17':25,'18':26,'19':27,'20':28,'21':29,'21.5':30,'22':31,'23':32,'24':33,'25':34,'26':35,'27':36,'27.5':37,'28':38,'29':39,'30':40,'31':41,'31.5':42,'32':43,'33':44,'34':45,'35':46}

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

def expanded_clarification(s,canonical):
    if s.get('clarification_paras'):
        return list(s['clarification_paras'])
    body=s.get('body') or (s.get('prelude_paras') or [''])[0]
    first=s.get('clarification') or s.get('footnote') or ''
    return [
      first,
      f"ومحل هذه الاشارة في الوصل {canonical} هو ضبط مقدار النتيجة بعد تمام البرهان والاعتراضات. التمهيد السابق عين جهة البحث بقوله: {body} فلا يدخل هذا البيان في المسلمات ولا يقوم مقام خطوة من خطوات البرهان.",
      "وعند استعمال هذه النتيجة لاحقا تحفظ الجهة التي ثبتت فيها وحدها. فلا ينقل حكم على الظهور الى الوجود ولا حكم على الوجود الى الوجوب ولا حكم على شرط او مادة الى علة او مصدر مستقل الا بجسر مصرح داخل البرهان اللاحق."
    ]

def text(p):return ''.join(x.text or '' for x in p.iter(W+'t')).strip()
def byid(root):return {p.get(W14+'paraId'):p for p in root.iter(W+'p') if p.get(W14+'paraId')}
def replace_text(p,value):
    ts=list(p.iter(W+'t'));assert ts,(p.get(W14+'paraId'),text(p))
    ts[0].text=value
    for x in ts[1:]:x.text=''
def make_para_like(src,pid,value,heading):
    p=deepcopy(src);p.set(W14+'paraId',pid)
    pp=p.find(W+'pPr')
    ps=pp.find(W+'pStyle') if pp is not None else None
    if ps is None:
        if pp is None:pp=E.SubElement(p,W+'pPr')
        ps=E.SubElement(pp,W+'pStyle')
    ps.set(W+'val','Heading3' if heading else 'Normal')
    replace_text(p,value)
    # Remove note references from the new visible clarification.
    for r in list(p.iter(W+'r')):
        if r.find(W+'footnoteReference') is not None:r.getparent().remove(r)
    return p
def remove_note_ref(p,fnroot):
    ids=[]
    for r in list(p.iter(W+'r')):
        ref=r.find(W+'footnoteReference')
        if ref is not None:
            ids.append(ref.get(W+'id'));r.getparent().remove(r)
    for i in ids:
        n=next((x for x in fnroot.findall(W+'footnote') if x.get(W+'id')==i),None)
        if n is not None:fnroot.remove(n)
    return ids
def main():
    ap=argparse.ArgumentParser();ap.add_argument('input',type=Path);ap.add_argument('output',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
    old9=json.loads(OLD9.read_text(encoding='utf-8'))
    records=[x for x in old9['sections'] if str(x['wasl'])=='9']
    assert len(records)==1
    later=json.loads(M1.read_text(encoding='utf-8'))['sections']+json.loads(M2.read_text(encoding='utf-8'))['sections']
    bounds=source_boundaries()
    with ZipFile(a.input) as z:
        root=E.fromstring(z.read(DOC),E.XMLParser(remove_blank_text=False,huge_tree=True))
        fnroot=E.fromstring(z.read(FN),E.XMLParser(remove_blank_text=False,huge_tree=True))
        ids=byid(root);changed=[];removed_notes=[]
        body=root.find(W+'body')
        def direct_index_for_pid(value):
            for i,x in enumerate(body):
                if any(p.get(W14+'paraId')==value for p in x.iter(W+'p')):return i
            raise ValueError(('missing boundary',value))
        def remove_direct_or_descendant(pidv):
            p=ids.get(pidv)
            if p is None:return
            parent=p.getparent()
            # Generated guidance paragraphs are direct body children in this pass.
            assert parent is body,(pidv,parent.tag)
            body.remove(p);ids.pop(pidv,None)
        def place_guidance_end(legacy,s,title_src,body_src,prelude_paras):
            canonical=MAP[str(legacy)];_,hi=bounds[str(legacy)]
            tid=s['title_id'];bid=s.get('body_id') or f'{int(tid,16)+1:08X}'
            ctid=s.get('clarification_title_id') or f'{int(tid,16)+2:08X}'
            cbid=s.get('clarification_body_id') or f'{int(tid,16)+3:08X}'
            clar_paras=expanded_clarification(s,canonical)
            prelude_ids=[bid]+[f'{int(bid,16)+j:08X}' for j in range(1,len(prelude_paras))]
            clar_ids=[cbid]+[f'{int(cbid,16)+j:08X}' for j in range(1,len(clar_paras))]
            for old in [tid,*prelude_ids,ctid,*clar_ids]:remove_direct_or_descendant(old)
            at=direct_index_for_pid(hi)
            hp=make_para_like(title_src,tid,'تمهيد',True);body.insert(at,hp);at+=1;ids[tid]=hp
            for pidv,value in zip(prelude_ids,prelude_paras):
                bp=make_para_like(body_src,pidv,value,False);body.insert(at,bp);at+=1;ids[pidv]=bp
            cp=make_para_like(title_src,ctid,'إشارة - توضيح',True);body.insert(at,cp);at+=1;ids[ctid]=cp
            for pidv,value in zip(clar_ids,clar_paras):
                bp=make_para_like(body_src,pidv,value,False);body.insert(at,bp);at+=1;ids[pidv]=bp
            return tid,prelude_ids,ctid,clar_ids,clar_paras,hi
        # The established editorial convention places the complete guidance block
        # at the connection boundary after proof and objections, immediately
        # before the next connection heading.  Prelude and clarification remain
        # distinct headings, never a merged "تمهيد واشارة".
        r=records[0];base=int(r['id'],16)
        title=ids[r['id']];prelude_body=ids[f'{base+1:08X}']
        s={'title_id':r['id'],'body_id':f'{base+1:08X}',
           'clarification_title_id':r['clarification_title_id'],
           'clarification_body_id':f'{base+2:08X}',
           'body':r['prelude_paras'][0],
           'clarification_paras':r['clarification_paras']}
        tid,pids,ctid,cbids,paras,hi=place_guidance_end('9',s,title,prelude_body,list(r['prelude_paras']))
        changed.append({'legacy':'9','canonical':13,'prelude_id':tid,'prelude_body_ids':pids,'clarification_id':ctid,'clarification_body_ids':cbids,'boundary':hi,'clarification_paragraphs':len(paras),'whole_guidance_at_connection_end':True})
        for s in later:
            legacy=str(s['wasl']);tid=s['title_id'];bid=s['body_id']
            title=ids[tid];prelude_body=ids[bid]
            assert text(title) in {'تمهيد واشارة','تمهيد وإشارة','تمهيد'}
            removed_notes.extend(remove_note_ref(prelude_body,fnroot))
            prelude_paras=list(s.get('prelude_paras') or [s['body']])
            tid2,pids,ctid,cbids,paras,hi=place_guidance_end(legacy,s,title,prelude_body,prelude_paras)
            changed.append({'legacy':legacy,'canonical':MAP[legacy],'prelude_id':tid2,'prelude_body_ids':pids,'clarification_id':ctid,'clarification_body_ids':cbids,'boundary':hi,'clarification_paragraphs':len(paras),'whole_guidance_at_connection_end':True})
        xml=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
        fnxml=E.tostring(fnroot,encoding='UTF-8',xml_declaration=True,standalone=True)
        with ZipFile(a.output,'w') as out:
            out.comment=z.comment
            for info in z.infolist():
                data=xml if info.filename==DOC else fnxml if info.filename==FN else z.read(info.filename)
                out.writestr(copy(info),data)
    with ZipFile(a.output) as z:assert z.testzip() is None
    report={'status':'split','canonical_connections':list(range(13,47)),'connections':len(changed),
      'merged_titles_remaining':0,'separate_preludes':len(changed),'separate_clarifications':len(changed),'clarifications_at_connection_end':len(changed),'preludes_at_connection_end':len(changed),'whole_guidance_at_connection_end':len(changed),
      'clarification_paragraphs':sum(x['clarification_paragraphs'] for x in changed),
      'removed_obsolete_guidance_footnotes':len(set(removed_notes)),'records':changed,
      'sha256':hashlib.sha256(a.output.read_bytes()).hexdigest()}
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(json.dumps({k:v for k,v in report.items() if k!='records'},ensure_ascii=False))
if __name__=='__main__':main()
