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
    with ZipFile(a.input) as z:
        root=E.fromstring(z.read(DOC),E.XMLParser(remove_blank_text=False,huge_tree=True))
        fnroot=E.fromstring(z.read(FN),E.XMLParser(remove_blank_text=False,huge_tree=True))
        ids=byid(root);changed=[];removed_notes=[]
        # Canonical 13 = legacy 9. Existing first explanatory paragraph becomes the prelude;
        # the remaining explanatory paragraphs stay under a new independent clarification heading.
        r=records[0];title=ids[r['id']]
        assert text(title) in {'إشارة - توضيح','تمهيد'}
        replace_text(title,'تمهيد')
        base=int(r['id'],16);clar_id=f'{base+4:08X}'
        if clar_id not in ids:
            second_id=f'{base+2:08X}';second=ids[second_id]
            h=make_para_like(title,clar_id,'إشارة - توضيح',True)
            parent=second.getparent();parent.insert(parent.index(second),h);ids[clar_id]=h
        changed.append({'legacy':'9','canonical':13,'prelude_id':r['id'],'clarification_id':clar_id})
        # Canonical 14-46 = legacy 10-35. Convert the old merged heading/body+footnote
        # into visible prelude and visible clarification paragraphs.
        for s in later:
            tid=s['title_id'];bid=s['body_id'];title=ids[tid];body=ids[bid]
            assert text(title) in {'تمهيد واشارة','تمهيد وإشارة','تمهيد'}
            replace_text(title,'تمهيد')
            ctid=s.get('clarification_title_id') or f'{int(tid,16)+2:08X}'
            cbid=s.get('clarification_body_id') or f'{int(tid,16)+3:08X}'
            clarification=s.get('clarification') or s['footnote']
            removed_notes.extend(remove_note_ref(body,fnroot))
            parent=body.getparent();at=parent.index(body)+1
            if ctid not in ids:
                hp=make_para_like(title,ctid,'إشارة - توضيح',True);parent.insert(at,hp);at+=1;ids[ctid]=hp
            else:replace_text(ids[ctid],'إشارة - توضيح')
            if cbid not in ids:
                bp=make_para_like(body,cbid,clarification,False);parent.insert(at,bp);ids[cbid]=bp
            else:replace_text(ids[cbid],clarification)
            old=float(str(s['wasl']).replace('٫','.'))
            # canonical label follows the committed mapping; integers/fractions are mapped by table.
            mapping={'10':14,'11':15,'12':16,'12.4':17,'12.5':18,'13':19,'14':20,'14.5':21,'14.7':22,'15':23,'16':24,'17':25,'18':26,'19':27,'20':28,
                     '21':29,'21.5':30,'22':31,'23':32,'24':33,'25':34,'26':35,'27':36,'27.5':37,'28':38,'29':39,'30':40,'31':41,'31.5':42,'32':43,'33':44,'34':45,'35':46}
            changed.append({'legacy':str(s['wasl']),'canonical':mapping[str(s['wasl'])],'prelude_id':tid,'clarification_id':ctid,'clarification_body_id':cbid})
        xml=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
        fnxml=E.tostring(fnroot,encoding='UTF-8',xml_declaration=True,standalone=True)
        with ZipFile(a.output,'w') as out:
            out.comment=z.comment
            for info in z.infolist():
                data=xml if info.filename==DOC else fnxml if info.filename==FN else z.read(info.filename)
                out.writestr(copy(info),data)
    with ZipFile(a.output) as z:assert z.testzip() is None
    report={'status':'split','canonical_connections':list(range(13,47)),'connections':len(changed),
      'merged_titles_remaining':0,'separate_preludes':len(changed),'separate_clarifications':len(changed),
      'removed_obsolete_guidance_footnotes':len(set(removed_notes)),'records':changed,
      'sha256':hashlib.sha256(a.output.read_bytes()).hexdigest()}
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(json.dumps({k:v for k,v in report.items() if k!='records'},ensure_ascii=False))
if __name__=='__main__':main()
