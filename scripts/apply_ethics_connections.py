#!/usr/bin/env python3
from zipfile import ZipFile
from lxml import etree as E
from pathlib import Path
from copy import copy
import argparse,json,hashlib,re,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import continuous_fitch as f
import repair_early_fitch as early

ROOT=Path(__file__).resolve().parents[1]
W=f.W; P=f.P
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
XML='{http://www.w3.org/XML/1998/namespace}'
DOC='word/document.xml'
CHAPTER_PID='7E455330';SUBTITLE_PID='0983184C';END_PID='18BD28BE'
GEN_PREFIX='A47'
SEM_PREFIX='E'
CAP='EthicsFitch'
DIGITS=str.maketrans('0123456789','٠١٢٣٤٥٦٧٨٩')

def txt(x): return ''.join(t.text or '' for t in x.iter(W+'t')).strip()
def pid(x): return x.get(P) if x.tag==W+'p' else None
def ar(n): return str(n).translate(DIGITS)
def style_of(p):
    x=p.find(W+'pPr/'+W+'pStyle')
    return x.get(W+'val') if x is not None else None

def paragraph(text,pid_value,style='Normal',bold=False):
    p=E.Element(W+'p',{P:pid_value,W14+'textId':'77777777'})
    pr=f.sub(p,'pPr');f.sub(pr,'pStyle',val=style)
    if style!='Normal':
        f.sub(pr,'keepNext');f.sub(pr,'keepLines')
    f.sub(pr,'bidi',val=1);f.sub(pr,'snapToGrid',val=0)
    f.sub(pr,'spacing',before=90 if style!='Normal' else 0,after=55,line=280,lineRule='auto')
    f.sub(pr,'jc',val='center')
    if style=='Normal':f.sub(pr,'outlineLvl',val=9)
    f.order(pr,f.PO)
    r=f.sub(p,'r');rp=f.sub(r,'rPr')
    f.sub(rp,'rFonts',ascii='Lotus Light' if style=='Normal' else 'A Jannat LT',
          hAnsi='Lotus Light' if style=='Normal' else 'A Jannat LT',
          cs='Lotus Light' if style=='Normal' else 'A Jannat LT')
    for k in ('b','bCs'): f.sub(rp,k,val=1 if (bold or style!='Normal') else 0)
    size=24 if style=='Normal' else 28
    f.sub(rp,'sz',val=size);f.sub(rp,'szCs',val=size);f.sub(rp,'rtl',val=1)
    t=f.sub(r,'t')
    if text[:1].isspace() or text[-1:].isspace():t.set(XML+'space','preserve')
    t.text=text
    return p

def active_edges(c):
    b=c.find(W+'tcPr/'+W+'tcBorders')
    return set() if b is None else {E.QName(x).localname for x in b if x.get(W+'val')=='single'}

def build_fitch(body,proof_ps,scopes,width):
    depth={};opening=set()
    for p in proof_ps:
        n=int(re.match(r'^([0-9٠-٩]+)',txt(p)).group(1).translate(str.maketrans('٠١٢٣٤٥٦٧٨٩','0123456789')))
        active=[(a,z) for a,z in scopes if a<=n<z]
        if active: depth[pid(p)]=len(active)
        if any(a==n for a,z in active):opening.add(pid(p))
    runs=[];run=[]
    for p in proof_ps:
        if pid(p) in depth:run.append(p)
        elif run:runs.append(run);run=[]
    if run:runs.append(run)
    rail_rows=0
    for group in runs:
        table=f.make_grid(body,group,depth,opening,width)
        table.find(W+'tblPr/'+W+'tblCaption').set(W+'val',CAP)
        for tr,p in zip(table.findall(W+'tr'),group):
            early.center(p);early.weight(p,False)
            cells=tr.findall(W+'tc')
            assert len(cells)-1==depth[pid(p)]
            # The opening horizontal rule must physically meet the innermost
            # active rail, matching the established Fitch convention.
            if pid(p) in opening:
                f.cell_format(cells[-2],{'right','bottom'})
            for j,c in enumerate(cells):
                want=({'right'} if j<len(cells)-1 else set()) | ({'bottom'} if pid(p) in opening and j>=len(cells)-2 else set())
                assert active_edges(c)==want,(pid(p),j,active_edges(c),want)
        rail_rows+=len(group)
    return rail_rows,len(runs)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('input',type=Path);ap.add_argument('output',type=Path);ap.add_argument('--report',type=Path,required=True)
    a=ap.parse_args()
    spec=json.loads((ROOT/'review/ethics-connections.json').read_text(encoding='utf-8'))
    with ZipFile(a.input) as z:
        root=E.fromstring(z.read(DOC),E.XMLParser(remove_blank_text=False,huge_tree=True))
        body=root.find(W+'body');children=list(body)
        chapter=next(x for x in children if pid(x)==CHAPTER_PID)
        subtitle=next(x for x in children if pid(x)==SUBTITLE_PID)
        terminal=next(x for x in children if pid(x)==END_PID)
        ci,si,ei=body.index(chapter),body.index(subtitle),body.index(terminal)
        assert ci<si<ei
        # Replace the complete ethics body on every run. The terminal section marker remains untouched.
        for x in list(body)[si+1:ei]: body.remove(x)
        used={p.get(P) for p in root.iter(W+'p') if p.get(P)}
        counter=1
        def nextpid():
            nonlocal counter
            while True:
                v=f'{GEN_PREFIX}{counter:05X}';counter+=1
                if v not in used: used.add(v);return v
        def semantic_pid(number,role,index):
            assert 47 <= number <= 56
            assert 0 <= role <= 8 and 0 <= index <= 0xFFFF
            v=f"{SEM_PREFIX}{number:02d}{role:X}{index:04X}"
            assert len(v)==8 and all(ch in "0123456789ABCDEF" for ch in v),v
            if v in used:
                raise AssertionError(("duplicate semantic paraId",v,number,role,index))
            used.add(v)
            return v
        def add(text,style='Normal',bold=False,pid_value=None):
            p=paragraph(text,pid_value or nextpid(),style,bold);body.insert(body.index(terminal),p);return p

        sec=body.find(W+'sectPr');pg=sec.find(W+'pgSz');mar=sec.find(W+'pgMar')
        width=int(pg.get(W+'w'))-int(mar.get(W+'left'))-int(mar.get(W+'right'))
        records=[];total_steps=0;total_rails=0;total_objections=0;total_assumptions=0;fitch_tables=0
        add('تمهيد باب الاخلاق','Heading3')
        add('يبنى هذا الباب على النتائج الحالية للنسق بعد اعادة الترقيم ويحفظ استقلال رتبة المعرفة عن رتبة الوجود عن رتبة العمل ولا يستعمل سقوط طريق المعرفة دليلا على عدم الموضوع ولا يجعل المصلحة الفردية واجبا اخلاقيا.')
        for section in spec['sections']:
            add(section['title'],'Heading3')
            for conn in section['connections']:
                num=conn['number']
                add(f"الوصل {ar(num)}",'Heading3',pid_value=semantic_pid(num,0,1))
                add(conn['title'],'Heading3',pid_value=semantic_pid(num,0,2))
                add('تمهيد','Heading3',pid_value=semantic_pid(num,0,3))
                preludes=conn.get('prelude_paras',[conn['prelude']])
                for i,x in enumerate(preludes,1):add(x,pid_value=semantic_pid(num,8,i))
                add('المسلمات','Heading3',pid_value=semantic_pid(num,0,4))
                for i,m in enumerate(conn['assumptions'],1):add(m,pid_value=semantic_pid(num,1,i))
                if conn.get('definitions'):
                    add('التعريفات','Heading3',pid_value=semantic_pid(num,0,5))
                    for i,d in enumerate(conn['definitions'],1):add(d,pid_value=semantic_pid(num,2,i))
                total_conn_steps=0;conn_rails=0;conn_tables=0
                add('البرهان','Heading3',pid_value=semantic_pid(num,0,6))
                proof_ps=[]
                for row in conn['proof']:
                    p=add(f"{ar(row['n'])} {row['text']}",pid_value=semantic_pid(num,3,row['n']))
                    proof_ps.append(p)
                rails,tables=build_fitch(body,proof_ps,[tuple(x) for x in conn['fitch_scopes']],width)
                conn_rails+=rails;conn_tables+=tables;total_conn_steps+=len(proof_ps)
                total_rails+=conn_rails;fitch_tables+=conn_tables;total_steps+=total_conn_steps;total_assumptions+=len(conn['assumptions'])
                add('ملحق الاعتراضات','Heading3',pid_value=semantic_pid(num,0,7))
                for i,o in enumerate(conn['objections'],1):
                    add(f"اعتراض {o['label']}: {o['text']}",pid_value=semantic_pid(num,4,i))
                    add(f"الجواب: {o['reply']}",pid_value=semantic_pid(num,5,i))
                total_objections+=len(conn['objections'])
                add('إشارة - توضيح','Heading3',pid_value=semantic_pid(num,0,8))
                clarifications=conn.get('clarification_paras',[conn['clarification']])
                for i,x in enumerate(clarifications,1):add(x,pid_value=semantic_pid(num,6,i))
                notes=conn.get('notes',[])
                if notes:
                    add('ملحوظات وتنبيهات','Heading3',pid_value=semantic_pid(num,0,9))
                    for i,x in enumerate(notes,1):add(x,pid_value=semantic_pid(num,7,i))
                records.append({
                    'connection':num,'status':conn['status'],'proof_steps':total_conn_steps,
                    'definitions':len(conn.get('definitions',[])),'assumptions':len(conn['assumptions']),'objections':len(conn['objections']),
                    'fitch_scopes':conn['fitch_scopes'],'fitch_rows':conn_rails,'fitch_tables':conn_tables,
                    'clarification_paragraphs':len(clarifications),'note_items':len(notes),
                    'semantic_para_ids':True
                })
        xml=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
        with ZipFile(a.output,'w') as out:
            out.comment=z.comment
            for info in z.infolist():
                out.writestr(copy(info),xml if info.filename==DOC else z.read(info.filename))
    with ZipFile(a.output) as z: assert z.testzip() is None
    result={
      'status':'applied_full_ethics_proofs','connections':[r['connection'] for r in records],
      'connection_count':len(records),'proof_steps':total_steps,'explicit_assumptions':total_assumptions,
      'objections':total_objections,'fitch_rows':total_rails,'fitch_tables':fitch_tables,
      'records':records,'legacy_reference_guard':spec['forbidden_legacy_refs'],
      'ontological_solipsism_status':spec.get('ontological_solipsism_status','not_established'),
      'sha256':hashlib.sha256(a.output.read_bytes()).hexdigest()
    }
    a.report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:v for k,v in result.items() if k!='records'},ensure_ascii=False))
if __name__=='__main__':main()
