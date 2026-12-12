#!/usr/bin/env python3
from zipfile import ZipFile
from lxml import etree as E
from pathlib import Path
from copy import copy
import argparse,json,hashlib,re,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import continuous_fitch as f
import repair_early_fitch as early
import apply_chapter_four_sections as chapter_four_sections

ROOT=Path(__file__).resolve().parents[1]
W=f.W;P=f.P
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
XML='{http://www.w3.org/XML/1998/namespace}'
DOC='word/document.xml';FN='word/footnotes.xml'
CHAPTER_PID='7E455330';SUBTITLE_PID='0983184C';END_PID='18BD28BE'
CAP='EthicsFitch';SIGNAL_DIV='EthicsSignalExhaustiveDivision';SIGNAL_CONN='EthicsSignalDivisionConnector';DIGITS=str.maketrans('0123456789','٠١٢٣٤٥٦٧٨٩')
INTERNAL={'المواد السابقة','المسلمات','التعريفات','البرهان','ملحق اعتراضات','ملحوظات وتنبيهات'}

def txt(x):return ''.join(t.text or '' for t in x.iter(W+'t')).strip()
def pid(x):return x.get(P) if x.tag==W+'p' else None
def ar(n):return str(n).translate(DIGITS)
def stable_pid(key,used):
    seed=0
    while True:
        raw=(key if seed==0 else f'{key}:{seed}').encode('utf-8')
        v=f'{int(hashlib.sha256(raw).hexdigest()[:8],16)&0x7FFFFFFF:08X}'
        seed+=1
        if v not in used:
            used.add(v);return v

def paragraph(text,pid_value,style='Normal'):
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
    font='Lotus Light' if style=='Normal' else 'A Jannat LT'
    f.sub(rp,'rFonts',ascii=font,hAnsi=font,cs=font)
    for k in ('b','bCs'):f.sub(rp,k,val=1 if style!='Normal' else 0)
    size=24 if style=='Normal' else 28
    f.sub(rp,'sz',val=size);f.sub(rp,'szCs',val=size);f.sub(rp,'rtl',val=1)
    t=f.sub(r,'t')
    if text[:1].isspace() or text[-1:].isspace():t.set(XML+'space','preserve')
    t.text=text
    return p

def add_footnote_ref(p,nid):
    r=f.sub(p,'r');rp=f.sub(r,'rPr');f.sub(rp,'rStyle',val='FootnoteReference');f.sub(rp,'rtl',val=1)
    f.sub(r,'footnoteReference',id=str(nid))

def make_footnote(nid,para_id,text):
    n=E.Element(W+'footnote',{W+'id':str(nid)})
    p=E.SubElement(n,W+'p',{P:para_id,W14+'textId':'77777777'})
    pr=f.sub(p,'pPr');f.sub(pr,'pStyle',val='FootnoteText');f.sub(pr,'bidi',val=1);f.sub(pr,'jc',val='right')
    f.sub(pr,'spacing',before=0,after=40,line=240,lineRule='auto');f.order(pr,f.PO)
    r0=f.sub(p,'r');rp0=f.sub(r0,'rPr');f.sub(rp0,'rStyle',val='FootnoteReference');f.sub(rp0,'rtl',val=1);f.sub(r0,'footnoteRef')
    r=f.sub(p,'r');rp=f.sub(r,'rPr');f.sub(rp,'rFonts',ascii='Traditional Arabic',hAnsi='Traditional Arabic',cs='Traditional Arabic')
    f.sub(rp,'b',val=0);f.sub(rp,'bCs',val=0);f.sub(rp,'sz',val=24);f.sub(rp,'szCs',val=24);f.sub(rp,'rtl',val=1)
    t=f.sub(r,'t');t.text=text
    return n

def active_edges(c):
    b=c.find(W+'tcPr/'+W+'tcBorders')
    return set() if b is None else {E.QName(x).localname for x in b if x.get(W+'val')=='single'}

def build_fitch(body,proof_ps,scopes,width):
    bynum={}
    for p in proof_ps:
        m=re.match(r'^([0-9٠-٩]+)',txt(p));assert m,(pid(p),txt(p))
        n=int(m.group(1).translate(str.maketrans('٠١٢٣٤٥٦٧٨٩','0123456789')))
        bynum[n]=p
    depth={};opening=set()
    for a,z in scopes:
        assert a<z,(a,z)
        assert a in bynum,(a,'missing Fitch opener')
        assert txt(bynum[a]).split(' ',1)[1].startswith('لنفرض'),(a,'Fitch opener must be an explicit temporary hypothesis',txt(bynum[a]))
        for n in range(a,z):
            assert n in bynum,(n,'Fitch scope gap',a,z)
            depth[pid(bynum[n])]=depth.get(pid(bynum[n]),0)+1
        opening.add(pid(bynum[a]))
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
            cells=tr.findall(W+'tc');assert len(cells)-1==depth[pid(p)]
            if pid(p) in opening:f.cell_format(cells[-2],{'right','bottom'})
            for j,c in enumerate(cells):
                want=({'right'} if j<len(cells)-1 else set()) | ({'bottom'} if pid(p) in opening and j>=len(cells)-2 else set())
                assert active_edges(c)==want,(pid(p),j,active_edges(c),want)
        rail_rows+=len(group)
    return rail_rows,len(runs)

def main():
    ap=argparse.ArgumentParser();ap.add_argument('input',type=Path);ap.add_argument('output',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
    spec=json.loads((ROOT/'review/ethics-connections.json').read_text(encoding='utf-8'))
    signal=json.loads((ROOT/'review/ethics-religious-source-signal.json').read_text(encoding='utf-8'))
    with ZipFile(a.input) as z:
        root=E.fromstring(z.read(DOC),E.XMLParser(remove_blank_text=False,huge_tree=True));body=root.find(W+'body');children=list(body)
        assert FN in z.namelist(),FN
        fnroot=E.fromstring(z.read(FN),E.XMLParser(remove_blank_text=False,huge_tree=True))
        for old in list(fnroot.findall(W+'footnote')):
            oid=int(old.get(W+'id'))
            if (47000 <= oid < 47100) or (32000 <= oid < 32100):fnroot.remove(old)
        chapter=next(x for x in children if pid(x)==CHAPTER_PID);subtitle=next(x for x in children if pid(x)==SUBTITLE_PID);terminal=next(x for x in children if pid(x)==END_PID)
        ci,si,ei=body.index(chapter),body.index(subtitle),body.index(terminal);assert ci<si<ei
        for x in list(body)[si+1:ei]:body.remove(x)
        used={p.get(P) for p in root.iter(W+'p') if p.get(P)}|{p.get(P) for p in fnroot.iter(W+'p') if p.get(P)}
        sec=body.find(W+'sectPr');pg=sec.find(W+'pgSz');mar=sec.find(W+'pgMar');width=int(pg.get(W+'w'))-int(mar.get(W+'left'))-int(mar.get(W+'right'))
        records=[];scope_rows=[];signal_records=[];signal_scope_rows=[];footnote_records=[];tot={'steps':0,'materials':0,'definitions':0,'objections':0,'claims':0,'fitch_rows':0,'fitch_tables':0}
        next_note=32000
        def add(key,text,style='Normal'):
            p=paragraph(text,stable_pid(key,used),style);body.insert(body.index(terminal),p);return p
        def note(p,key,text):
            nonlocal next_note
            assert next_note<32100
            nid=next_note;next_note+=1
            npid=stable_pid('ethics:footnote:'+key,used)
            add_footnote_ref(p,nid);fnroot.append(make_footnote(nid,npid,text))
            footnote_records.append({'id':nid,'para_id':npid,'anchor_pid':pid(p),'key':key,'text':text})
        def render_guidance(prefix,items,placement):
            out=[]
            for gi,g in enumerate([x for x in items if x.get('placement')==placement],1):
                h=add(f'{prefix}:guidance:{placement}:{gi}:h',g['title'],'Heading3')
                ps=[]
                for pi,q in enumerate(g.get('paras',[]),1):
                    p=add(f'{prefix}:guidance:{placement}:{gi}:{pi}',q);ps.append(p)
                    for fi,ft in enumerate(g.get('footnotes',[]),1):
                        if int(ft.get('paragraph',0))==pi:note(p,f'{prefix}:{g["id"]}:{pi}:{fi}',ft['text'])
                out.append({'id':g['id'],'title':g['title'],'heading_pid':pid(h),'paragraph_pids':[pid(p) for p in ps]})
            return out
        def signal_table(caption,cols,bidi=False):
            t=E.Element(W+'tbl');pr=f.sub(t,'tblPr')
            if bidi:f.sub(pr,'bidiVisual',val=1)
            f.sub(pr,'tblW',w=width,type='dxa');f.sub(pr,'jc',val='center');f.sub(pr,'tblCellSpacing',w=0,type='dxa');f.sub(pr,'tblInd',w=0,type='dxa')
            b=f.sub(pr,'tblBorders')
            for side in ('top','left','bottom','right','insideH','insideV'):f.sub(b,side,val='nil')
            f.sub(pr,'tblLayout',type='fixed');m=f.sub(pr,'tblCellMar')
            for side in ('top','left','bottom','right'):f.sub(m,side,w=90,type='dxa')
            f.sub(pr,'tblCaption',val=caption)
            g=f.sub(t,'tblGrid')
            for w in cols:f.sub(g,'gridCol',w=int(w))
            return t
        def signal_cell_width(tc,w):
            pr=tc.find(W+'tcPr')
            if pr is None:pr=f.sub(tc,'tcPr')
            f.sub(pr,'tcW',w=int(w),type='dxa');f.sub(pr,'vAlign',val='top')
        def signal_borders(tc,active=()):
            pr=tc.find(W+'tcPr')
            if pr is None:pr=f.sub(tc,'tcPr')
            b=f.sub(pr,'tcBorders')
            for side in ('top','left','bottom','right','insideH','insideV'):
                e=f.sub(b,side,val='single' if side in active else 'nil')
                if side in active:
                    e.set(W+'sz','5');e.set(W+'color','555555');e.set(W+'space','0')
        def signal_tiny(tc):
            p=f.sub(tc,'p');pr=f.sub(p,'pPr');f.sub(pr,'spacing',before=0,after=0,line=8,lineRule='exact')
            r=f.sub(p,'r');rp=f.sub(r,'rPr');f.sub(rp,'sz',val=2);f.sub(rp,'szCs',val=2);f.sub(r,'t').text=''
        def signal_connector(top=True):
            q=width//4;cols=[q,q,q,width-3*q];t=signal_table(SIGNAL_CONN,cols)
            layout=[('trunk',180),('split',180)] if top else [('merge',180),('trunk',180)]
            for kind,h in layout:
                tr=f.sub(t,'tr');rp=f.sub(tr,'trPr');f.sub(rp,'cantSplit');f.sub(rp,'trHeight',val=h,hRule='exact')
                for i,w in enumerate(cols):
                    tc=f.sub(tr,'tc');signal_cell_width(tc,w);active=set()
                    if kind=='trunk' and i==1:active.add('right')
                    if kind=='split':
                        if i in (1,2):active.add('top')
                        if i in (0,2):active.add('right')
                    if kind=='merge':
                        if i in (1,2):active.add('bottom')
                        if i in (0,2):active.add('right')
                    signal_borders(tc,active);signal_tiny(tc)
            return t
        def render_signal(sig):
            prefix=f"ethics:signal:{sig['id']}";division=sig['exhaustive_division']
            all_steps={int(row['n']):row for row in sig['proof']}
            covered=[int(x) for x in division['coverage_steps']]
            asteps=[int(x) for x in division['branch_a']['steps']]
            bsteps=[int(x) for x in division['branch_b']['steps']]
            recon=[int(x) for x in division['reconvergence_steps']]
            groups=[set(covered),set(asteps),set(bsteps),set(recon)]
            assert sorted(covered+asteps+bsteps+recon)==list(range(1,len(sig['proof'])+1))
            assert sum(len(x) for x in groups)==len(set().union(*groups))==len(sig['proof'])
            th=add(prefix+':title',sig['title'],'Heading3')
            mh=add(prefix+':axioms:h','المسلمات','Normal')
            mp=add(prefix+':axioms:0',sig['axiom_statement'])
            dh=add(prefix+':definitions:h','التعريفات','Normal')
            dpids=[pid(add(f'{prefix}:d:{i}',d)) for i,d in enumerate(sig['definitions'],1)]
            ph=add(prefix+':proof:h','البرهان','Normal')
            divh=add(prefix+':division:h',division['heading'],'Heading3')
            divp=add(prefix+':division:dividendum',division['dividendum'])
            proof_pids={}
            for n in covered:
                row=all_steps[n];p=add(f'{prefix}:proof:{n}',f"{ar(n)} {row['text']}");proof_pids[n]=pid(p)
            top=signal_connector(True);body.insert(body.index(terminal),top)
            half=width//2;bt=signal_table(SIGNAL_DIV,[half,width-half],True);br=f.sub(bt,'tr');brp=f.sub(br,'trPr');f.sub(brp,'cantSplit')
            branch_head_pids=[]
            for key,branch,steps,w in [('a',division['branch_a'],asteps,half),('b',division['branch_b'],bsteps,width-half)]:
                tc=f.sub(br,'tc');signal_cell_width(tc,w);signal_borders(tc)
                hp=paragraph(branch['label'],stable_pid(f'{prefix}:division:branch:{key}:h',used),'Heading3');tc.append(hp);branch_head_pids.append(pid(hp))
                for n in steps:
                    row=all_steps[n];p=paragraph(f"{ar(n)} {row['text']}",stable_pid(f'{prefix}:proof:{n}',used),'Normal');tc.append(p);proof_pids[n]=pid(p)
            body.insert(body.index(terminal),bt)
            bottom=signal_connector(False);body.insert(body.index(terminal),bottom)
            for n in recon:
                row=all_steps[n];p=add(f'{prefix}:proof:{n}',f"{ar(n)} {row['text']}");proof_pids[n]=pid(p)
            ppids=[proof_pids[n] for n in range(1,len(sig['proof'])+1)]
            oh=add(prefix+':objections:h','ملحق اعتراضات','Normal')
            opids=[]
            for i,o in enumerate(sig['objections'],1):
                objection=add(f'{prefix}:objection:{i}',f"اعتراض {o['label']}: {o['text']}")
                reply=add(f'{prefix}:reply:{i}',f"الجواب: {o['reply']}")
                early.weight(objection,False);early.weight(reply,False)
                opids.extend([pid(objection),pid(reply)])
            division_pids=[pid(divh),pid(divp)]+branch_head_pids
            signal_scope_rows.append({'signal':sig['id'],'title_pid':pid(th),'axiom_heading_pid':pid(mh),'axiom_pids':[pid(mp)],
                'definition_heading_pid':pid(dh),'definition_pids':dpids,'proof_heading_pid':pid(ph),'proof_pids':ppids,
                'division_pids':division_pids,'objection_heading_pid':pid(oh),'objection_reply_pids':opids,'formal_declarations':sig['formal_declarations']})
            signal_records.append({'id':sig['id'],'title':sig['title'],'status':sig['status'],
                'definitions':len(sig['definitions']),'proof_steps':len(sig['proof']),'objections':len(sig['objections']),
                'fitch_scopes':[],'fitch_rows':0,'fitch_tables':0,'axioms':len(sig.get('axioms',[])),
                'exhaustive_division':{'coverage_steps':covered,'branch_a_steps':asteps,'branch_b_steps':bsteps,'reconvergence_steps':recon,
                    'coverage_formal':division['coverage_formal'],'disjoint_formal':division['disjoint_formal'],'no_third_formal':division['no_third_formal'],
                    'native_word_divisions':1,'native_word_connectors':2}})
        intro_title=spec.get('chapter_intro_title')
        intro_paras=spec.get('chapter_intro_paras',[])
        assert intro_title=='تمهيد باب الاخلاق',('unexpected ethics prelude title',intro_title)
        assert len(intro_paras)>=6,('missing merged ethics chapter prelude')
        add('ethics:intro:h',intro_title,'Heading2')
        for i,q in enumerate(intro_paras,1):
            add(f'ethics:intro:{i}',q)
        theses=spec.get('chapter_theses',[])
        if theses:
            add('ethics:theses:h','الأطروحات الجديدة','Heading3')
            for th in theses:
                refs=' و'.join(f'الوصل {ar(n)}' for n in th.get('connections',[]))
                suffix=f' ({refs})' if refs else ''
                add(f"ethics:thesis:{th['n']}",f"أطروحة {ar(th['n'])} {th['text']}{suffix}")
        chapter_guidance=render_guidance('ethics:chapter',spec.get('chapter_guidance',[]),'after_theses')
        assert spec.get('chapter_axioms',[])==[],spec.get('chapter_axioms')
        chapter_axiom_pids=[]
        for si2,section in enumerate(spec['sections'],1):
            add(f'ethics:section:{si2}:h',section['title'],'Heading3')
            for conn in section['connections']:
                n=conn['number'];prefix=f'ethics:w{n}'
                hp=add(prefix+':unit',f"الوصل {ar(n)}",'Heading3');tp=add(prefix+':title',conn['title'],'Heading3')
                before_guidance=render_guidance(prefix,conn.get('guidance_items',[]),'before_materials')
                cpids=[]
                materials_heading=conn.get('materials_heading','المقدمات')
                ah=add(prefix+':materials:h',materials_heading,'Normal')
                apids=[]
                for i,m in enumerate(conn['materials'],1):apids.append(pid(add(f'{prefix}:material:{i}',m)))
                definition_heading=conn.get('definitions_heading','التعريفات')
                dh=add(prefix+':definitions:h',definition_heading,'Normal')
                dpids=[]
                for i,d in enumerate(conn['definitions'],1):dpids.append(pid(add(f'{prefix}:d:{i}',d)))
                ph=add(prefix+':proof:h','البرهان','Normal')
                proof_ps=[];ppids=[]
                for row in conn['proof']:
                    p=add(f'{prefix}:proof:{row["n"]}',f"{ar(row['n'])} {row['text']}");proof_ps.append(p);ppids.append(pid(p))
                rails,tables=build_fitch(body,proof_ps,[tuple(x) for x in conn['fitch_scopes']],width)
                after_proof_guidance=render_guidance(prefix,conn.get('guidance_items',[]),'after_proof')
                oh=add(prefix+':objections:h','ملحق اعتراضات','Normal')
                opids=[]
                for i,o in enumerate(conn['objections'],1):
                    objection=add(f'{prefix}:objection:{i}',f"اعتراض {o['label']}: {o['text']}")
                    reply=add(f'{prefix}:reply:{i}',f"الجواب: {o['reply']}")
                    early.weight(objection,False);early.weight(reply,False)
                    opids.append(pid(objection));opids.append(pid(reply))
                after_objection_guidance=render_guidance(prefix,conn.get('guidance_items',[]),'after_objections')
                pre_heads=[x['heading_pid'] for x in before_guidance];pre_pids=[p for x in before_guidance for p in x['paragraph_pids']]
                post_heads=[x['heading_pid'] for x in after_proof_guidance];post_pids=[p for x in after_proof_guidance for p in x['paragraph_pids']]
                tail_heads=[x['heading_pid'] for x in after_objection_guidance];tail_pids=[p for x in after_objection_guidance for p in x['paragraph_pids']]
                scope_rows.append({'connection':n,'unit_pid':pid(hp),'title_pid':pid(tp),
                    'prelude_heading_pid':pre_heads[0] if pre_heads else None,'prelude_pids':pre_pids,
                    'claims_heading_pid':None,'claim_pids':cpids,
                    'material_heading_pid':pid(ah),'material_pids':apids,'definition_heading_pid':pid(dh),'definition_pids':dpids,
                    'proof_heading_pid':pid(ph),'proof_pids':ppids,'objection_heading_pid':pid(oh),'objection_reply_pids':opids,
                    'clarification_heading_pid':post_heads[0] if post_heads else None,'clarification_pids':post_pids,
                    'notes_heading_pid':tail_heads[0] if tail_heads else None,'note_pids':tail_pids,
                    'guidance':before_guidance+after_proof_guidance+after_objection_guidance,
                    'formal_declarations':conn['formal_declarations']})
                records.append({'connection':n,'status':conn['status'],'proof_steps':len(conn['proof']),'materials':len(conn['materials']),
                    'definitions':len(conn['definitions']),'objections':len(conn['objections']),'claims':len(conn.get('preserved_claims',[])),
                    'guidance_items':len(conn.get('guidance_items',[])),
                    'fitch_scopes':conn['fitch_scopes'],'fitch_rows':rails,'fitch_tables':tables})
                tot['steps']+=len(conn['proof']);tot['materials']+=len(conn['materials']);tot['definitions']+=len(conn['definitions']);tot['objections']+=len(conn['objections']);tot['claims']+=len(conn.get('preserved_claims',[]));tot['fitch_rows']+=rails;tot['fitch_tables']+=tables
                if n==int(signal['placement']['after_connection']):render_signal(signal)
        chapter_sections=chapter_four_sections.apply(body)
        xml=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
        fnxml=E.tostring(fnroot,encoding='UTF-8',xml_declaration=True,standalone=True)
        with ZipFile(a.output,'w') as out:
            out.comment=z.comment
            for info in z.infolist():
                payload=xml if info.filename==DOC else fnxml if info.filename==FN else z.read(info.filename)
                out.writestr(copy(info),payload)
    with ZipFile(a.output) as z:assert z.testzip() is None
    result={'status':'applied_ethics_derived_connections','connections':[x['connection'] for x in records],'connection_count':len(records),
      'chapter_axiom_pids':chapter_axiom_pids,'chapter_axioms':0,'foundation_mode':spec['foundation_mode'],
      'proof_steps':tot['steps'],'materials':tot['materials'],'definitions':tot['definitions'],'objections':tot['objections'],'preserved_claims':tot['claims'],
      'fitch_rows':tot['fitch_rows'],'fitch_tables':tot['fitch_tables'],'records':records,'scope_rows':scope_rows,
      'standalone_signals':signal_records,'signal_scope_rows':signal_scope_rows,
      'chapter_intro_title':spec.get('chapter_intro_title'),'chapter_intro_paragraphs':len(spec.get('chapter_intro_paras',[])),'chapter_intro_merged_old_and_new':True,
      'chapter_sections':chapter_sections,'chapter_theses':len(spec.get('chapter_theses',[])),'chapter_guidance':chapter_guidance,
      'ethics_footnotes':footnote_records,
      'ontological_solipsism_status':spec['ontological_solipsism_status'],
      'objective_moral_nihilism_status':spec['objective_moral_nihilism_status'],
      'practical_egoism_status':spec['practical_egoism_status'],
      'legacy_reference_guard':spec['forbidden_legacy_refs'],'sha256':hashlib.sha256(a.output.read_bytes()).hexdigest()}
    a.report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:v for k,v in result.items() if k not in {'records','scope_rows'}},ensure_ascii=False))
if __name__=='__main__':main()
