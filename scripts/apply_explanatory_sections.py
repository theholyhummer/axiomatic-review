#!/usr/bin/env python3
"""Apply requested explanatory passages, front terminology rows and native footnotes.
The permanent manifest is independent of the inferential revision ledger.
Byte splices preserve every pre-existing paragraph other than footnote-reference runs."""
from pathlib import Path
from zipfile import ZipFile
from copy import copy
import hashlib,json,re,sys
from xml.sax.saxutils import escape
from xml.etree import ElementTree as ET
from apply_verified_edits import source_paragraphs
from apply_arabic_layout import tx, NOTE_PR, note_ref, ref
ROOT=Path(__file__).resolve().parents[1]
MANIFEST=ROOT/'review/explanatory-sections.json'
DOC='word/document.xml'
FN='word/footnotes.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
def pars(raw):
    r=ET.fromstring(raw); ps=[p for p in r.iter(W+'p') if W14+'paraId' in p.attrib]
    assert len(ps)==len({p.get(W14+'paraId') for p in ps})
    return r,{p.get(W14+'paraId'):p for p in ps}
def plain(p):return ''.join(t.text or '' for t in p.iter(W+'t'))
def paragraph(pid,text,heading=False,table=False,bold=False):
    style='Heading3' if heading else 'Normal'
    pr=f'<w:pStyle w:val="{style}"/>'+('<w:keepNext/><w:keepLines/>' if heading else '')+'<w:bidi/><w:snapToGrid w:val="0"/>'
    pr+='<w:spacing w:before="'+('100' if heading else '0')+'" w:after="'+('60' if table else '80')+'" w:line="280" w:lineRule="auto"/><w:jc w:val="'+('right' if heading or table else 'both')+'"/>'
    if not heading:pr+='<w:outlineLvl w:val="9"/>'
    return (f'<w:p w14:paraId="{pid}" w14:textId="77777777"><w:pPr>'+pr+'</w:pPr>'+tx(text,16 if not heading else 18,heading or bold)+'</w:p>').encode()
def splice(raw,changes):
    out=[];end=0
    for a,b,data in sorted(changes,key=lambda x:x[0]):
        assert a>=end
        out.extend((raw[end:a],data));end=b
    return b''.join([*out,raw[end:]])
def _patch_explanations(path):
    data=json.loads(MANIFEST.read_text())
    with ZipFile(path) as z: old=z.read(DOC); oldfn=z.read(FN)
    root,prior=pars(old)
    if '76E00001' in prior:
        # Already applied; verify presence rather than add twice.
        for i,s in enumerate(data['sections']):
            assert plain(prior[f'{0x76E00001+i*16:08X}'])==s['title']
        print('Explanatory batch already present; unchanged.');return
    anchors={s['before'] for s in data['sections']}|{s['anchor'] for s in data['footnotes']}|{'3E01C129','645C137D','3B649B32','1DA29F83'}
    loc=source_paragraphs(old,anchors)
    assert loc.keys()==anchors,anchors-loc.keys()
    patches=[];expected={};sections=[]
    for i,s in enumerate(data['sections']):
        pid=f'{0x76E00001+i*16:08X}'; items=[(pid,s['title'],True)]
        for j,t in enumerate(s['paras'],1):items.append((f'{0x76E00001+i*16+j:08X}',t,False))
        assert 1<=len(s['paras'])<=5
        expected.update({p:t for p,t,_ in items})
        pos=loc[s['before']].start
        patches.append((pos,pos,b''.join(paragraph(p,t,h) for p,t,h in items)))
        sections.append((s['before'],[p for p,_,_ in items]))
    # Clone the existing terminology row, preserving its cell widths, borders and order.
    ids=['3E01C129','645C137D','3B649B32','1DA29F83']
    st=list(re.finditer(rb'<w:tr(?=[\s>])[^>]*>',old[:loc[ids[0]].start]))[-1].start()
    en=old.index(b'</w:tr>',loc[ids[-1]].stop)+len(b'</w:tr>')
    row=old[st:en];assert len(re.findall(rb'<w:tc(?=[\s>])',row))==4
    clone=[]
    for i,vals in enumerate(data['rows']):
        edits=[]
        for j,(pid,t) in enumerate(zip(ids,vals)):
            new=f'{0x76E01000+i*16+j:08X}';expected[new]=t
            edits.append((loc[pid].start-st,loc[pid].stop-st,paragraph(new,t,table=True,bold=True)))
        clone.append(splice(row,edits))
    patches.append((en,en,b''.join(clone)))
    # Actual Word footnotes, using the existing Arabic footnote style helpers.
    fnroot=ET.fromstring(oldfn)
    used={int(n.get(W+'id')) for n in fnroot.findall(W+'footnote')}
    first=max(used)+1;fnpieces=[];refanchors=set();newnotes={}
    for i,n in enumerate(data['footnotes']):
        pid=n['anchor'];nid=first+i;refanchors.add(pid)
        assert not list(prior[pid].iter(W+'footnoteReference'))
        pos=loc[pid].stop-len(b'</w:p>')
        patches.append((pos,pos,ref(nid)))
        noteid=f'{0x76E02000+i:08X}'
        fnpieces.append((f'<w:footnote w:id="{nid}"><w:p w14:paraId="{noteid}" w14:textId="77777777">'+NOTE_PR+note_ref().decode()+tx(n['text'],12)+'</w:p></w:footnote>').encode())
        newnotes[str(nid)]=n['text']
    newfn=oldfn.replace(b'</w:footnotes>',b''.join(fnpieces)+b'</w:footnotes>')
    new=splice(old,patches);nr,ps=pars(new)
    assert not set(expected)&set(prior)
    assert set(ps)==set(prior)|set(expected)
    assert [p for p in ps if p in prior]==list(prior)
    for pid,p in prior.items():
        if pid in refanchors:assert plain(p)==plain(ps[pid])
        else:assert ET.tostring(p)==ET.tostring(ps[pid]),pid
    for pid,t in expected.items():assert plain(ps[pid])==t,pid
    body=list(nr.find(W+'body'))
    bodyids=[p.get(W14+'paraId') for p in body]
    for anchor,ids2 in sections:
        i=bodyids.index(anchor);assert bodyids[i-len(ids2):i]==ids2,(anchor,ids2)
        assert ps[ids2[0]].find(W+'pPr/'+W+'pStyle').get(W+'val')=='Heading3'
    assert [ET.tostring(x) for x in root.iter(M+'oMath')]==[ET.tostring(x) for x in nr.iter(M+'oMath')]
    assert [ET.tostring(x) for x in root.iter(W+'sectPr')]==[ET.tostring(x) for x in nr.iter(W+'sectPr')]
    fr=ET.fromstring(newfn);notes={n.get(W+'id'):n for n in fr.findall(W+'footnote')}
    for n in fnroot:assert ET.tostring(n)==ET.tostring(notes[n.get(W+'id')])
    positive={k for k in notes if int(k)>0}
    refs=[x.get(W+'id') for x in nr.iter(W+'footnoteReference')]
    assert len(refs)==len(set(refs)) and set(refs)==positive
    for k,t in newnotes.items():
        note=notes[k];assert plain(note).strip()==t
        assert note.find('.//'+W+'bidi') is not None and note.find('.//'+W+'jc').get(W+'val')=='right'
        assert len(list(note.iter(W+'footnoteRef')))==1
    tmp=path.with_suffix('.explanatory.tmp')
    with ZipFile(path) as a,ZipFile(tmp,'w') as b:
        b.comment=a.comment
        for member in a.infolist():
            b.writestr(copy(member),new if member.filename==DOC else newfn if member.filename==FN else a.read(member))
    with ZipFile(path) as a,ZipFile(tmp) as b:
        assert b.testzip() is None and a.namelist()==b.namelist()
        assert all(a.read(n)==b.read(n) for n in a.namelist() if n not in (DOC,FN))
    tmp.replace(path)
    print('Verified explanatory sections:',len(sections),'new paragraphs:',len(expected),'terminology rows:',len(data['rows']),'native RTL footnotes:',len(newnotes))
    print('Preserved pre-existing paragraph content/order, math, sections, notes and all other package parts.')
    print('Structural verification only; visual full-book render not performed.')
def patch(path):
    _patch_explanations(path)
    from apply_prior_logic_word import MANUSCRIPT, patch as patch_logic
    if MANUSCRIPT.exists():
        patch_logic(path)
    from apply_transition_word import patch as patch_transition
    patch_transition(path)
    from apply_intro_allusions import patch as patch_intro_allusions
    patch_intro_allusions(path)
    from apply_intro_polish import patch as patch_intro_polish
    patch_intro_polish(path)
    from apply_preliminaries_one_exact_evidence import patch as patch_exact_evidence
    patch_exact_evidence(path)
    from apply_preliminaries_objection_detail import patch as patch_preliminaries_objections
    patch_preliminaries_objections(path)
    from apply_additional_footnotes import patch as patch_additional_footnotes
    patch_additional_footnotes(path)
    from apply_chapter25_full_closure import patch as patch_chapter25_closure
    patch_chapter25_closure(path)
    from apply_cross_scope_objection_refs import patch as patch_cross_scope_objections
    patch_cross_scope_objections(path)
    from apply_obligations_final_closure import patch as patch_obligations_final_closure
    patch_obligations_final_closure(path)
    from normalize_book_layout import patch as patch_book_layout
    patch_book_layout(path)
    from split_qabli_headings import patch as patch_qabli_headings
    patch_qabli_headings(path)
    from normalize_footnote_layout import patch as patch_footnote_layout
    patch_footnote_layout(path)
    from polish_preliminary_prose import patch as patch_preliminary_prose
    patch_preliminary_prose(path)
    from apply_native_front_toc import patch as patch_native_front_toc
    patch_native_front_toc(path)
    from set_notice_regular_weight import patch as patch_notice_weight
    patch_notice_weight(path)
    from bold_shared_explanatory_rows import patch as patch_shared_bold
    patch_shared_bold(path)
    from apply_chapter25_borderless import patch as patch_chapter25_borderless
    patch_chapter25_borderless(path)
    from polish_reviewed_arabic import patch as patch_arabic_prose
    patch_arabic_prose(path)
    from normalize_arabic_parentheses import patch as patch_parentheses
    patch_parentheses(path)

if __name__=='__main__':
    source=ROOT/'source/r2.docx'
    assert hashlib.sha256(source.read_bytes()).hexdigest()=='326899c9f7ae7e29626873a8daceaca2f9f4600cb5141f373e23a992204ffd02'
    patch(Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/'edits/r2-reviewed.docx')
