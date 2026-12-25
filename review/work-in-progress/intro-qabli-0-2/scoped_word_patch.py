#!/usr/bin/env python3
"""Anchored native Word patch. Fails closed on overlapping edits. No whole-document replacement."""
import argparse, hashlib, gzip, json, zipfile, difflib, copy
from pathlib import Path
from lxml import etree as E
W='http://schemas.openxmlformats.org/wordprocessingml/2006/main'
W14='http://schemas.microsoft.com/office/word/2010/wordml'
PARTS=('word/document.xml','word/footnotes.xml')
def sha(b):return hashlib.sha256(b).hexdigest()
def canonical(n):return E.tostring(n,method='c14n')
def node_id(n):
    if n.tag=='{'+W+'}footnote': return 'note:'+str(n.get('{'+W+'}id'))
    p=next((q for q in n.iter('{'+W+'}p') if q.get('{'+W14+'}paraId')),None)
    return ('p:'+p.get('{'+W14+'}paraId')) if p is not None else None
def container(raw,part):
    root=E.fromstring(raw)
    return root,(root.find('{'+W+'}body') if part==PARTS[0] else root)
def fingerprint(n):return sha(canonical(n))
def records(n):
    return {'id':node_id(n),'sha256':fingerprint(n),'xml':E.tostring(n,encoding='unicode',with_tail=False)}
def freeze(base,new,out):
    patch={'format':'scoped_ooxml_body_and_footnotes_v1','base_sha256':sha(base.read_bytes()),'candidate_sha256':sha(new.read_bytes()),'status':'draft_not_approved','parts':{}}
    with zipfile.ZipFile(base) as a,zipfile.ZipFile(new) as b:
        assert a.namelist()==b.namelist()
        assert all(a.read(p)==b.read(p) for p in a.namelist() if p not in PARTS)
        for p in PARTS:
            _,aa=container(a.read(p),p);_,bb=container(b.read(p),p)
            ahi=[fingerprint(n) for n in aa];bhi=[fingerprint(n) for n in bb]
            ops=[]
            for tag,i,j,k,l in difflib.SequenceMatcher(None,ahi,bhi,autojunk=False).get_opcodes():
                if tag=='equal':continue
                ops.append({'old':[{'id':node_id(aa[m]),'sha256':ahi[m]} for m in range(i,j)],'new':[records(bb[m]) for m in range(k,l)],
                            'left': {'id':node_id(aa[i-1]),'sha256':ahi[i-1]} if i else None,'right':{'id':node_id(aa[j]),'sha256':ahi[j]} if j<len(aa) else None})
            patch['parts'][p]={'base_xml_sha256':sha(a.read(p)),'candidate_xml_sha256':sha(b.read(p)),'ops':ops}
    out.write_bytes(gzip.compress(json.dumps(patch,ensure_ascii=False,separators=(',',':')).encode(),mtime=0))
    print('operations',[(p,len(d['ops']),sum(len(o['old']) for o in d['ops']),sum(len(o['new']) for o in d['ops'])) for p,d in patch['parts'].items()], 'size',out.stat().st_size)
def matches(n,r):return fingerprint(n)==r['sha256'] and node_id(n)==r['id']
def apply(base,patchfile,out,proof_candidate=None):
    patch=json.loads(gzip.decompress(patchfile.read_bytes()))
    if patch['format']!='scoped_ooxml_body_and_footnotes_v1':raise ValueError('patch format')
    changed={}
    with zipfile.ZipFile(base) as a:
        for p,d in patch['parts'].items():
            root,c=container(a.read(p),p); initial=list(c); hashes=[fingerprint(n) for n in initial]; todo=[]
            for op in d['ops']:
                old=op['old']; left=op['left'];right=op['right']; n=len(old)
                if n:
                    candidates=[i for i,h in enumerate(hashes) if h==old[0]['sha256'] and i+n<=len(initial) and all(matches(initial[i+j],m) for j,m in enumerate(old))]
                else:
                    candidates=[i for i in range(len(initial)+1) if (i>0 and left and matches(initial[i-1],left) or i==0 and left is None) and (i<len(initial) and right and matches(initial[i],right) or i==len(initial) and right is None)]
                if len(candidates)!=1:raise ValueError('CONFLICT or ambiguous patch location: '+p+' '+str([x['id'] for x in old[:3]]))
                i=candidates[0];todo.append((i,i+n,op))
            todo.sort()
            if any(a2[0]<a1[1] for a1,a2 in zip(todo,todo[1:])):raise ValueError('overlapping patch')
            for i,j,op in reversed(todo):
                for node in list(c)[i:j]:c.remove(node)
                for k,row in enumerate(op['new']):
                    node=E.fromstring(row['xml'].encode())
                    if fingerprint(node)!=row['sha256'] or node_id(node)!=row['id']:raise ValueError('invalid patch row')
                    c.insert(i+k,node)
            changed[p]=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
        # Protect against collisions with other worktrees, with note identity and mappings checked before writing.
        doc=E.fromstring(changed[PARTS[0]]);notes=E.fromstring(changed[PARTS[1]])
        ids=[n.get('{'+W14+'}paraId') for n in doc.iter('{'+W+'}p') if n.get('{'+W14+'}paraId')]
        base_doc=E.fromstring(a.read(PARTS[0]));base_ids=[n.get('{'+W14+'}paraId') for n in base_doc.iter('{'+W+'}p') if n.get('{'+W14+'}paraId')]
        from collections import Counter
        before=Counter(base_ids);after=Counter(ids)
        if any(v>max(before[k],1) for k,v in after.items()):raise ValueError('new paraId collision')
        note_ids=[n.get('{'+W+'}id') for n in notes.iter('{'+W+'}footnote')]
        if len(set(note_ids))!=len(note_ids):raise ValueError('note ID collision')
        refs=[n.get('{'+W+'}id') for n in doc.iter('{'+W+'}footnoteReference')]
        if not set(refs)<=set(note_ids):raise ValueError('orphan note reference')
        if proof_candidate:
            with zipfile.ZipFile(proof_candidate) as b:
                for p,raw in changed.items():
                    assert canonical(E.fromstring(raw))==canonical(E.fromstring(b.read(p))),p
        with zipfile.ZipFile(out,'w') as z:
            z.comment=a.comment
            for i in a.infolist():
                z.writestr(copy.copy(i),changed.get(i.filename,a.read(i.filename)))
    print('Applied scoped patch',out,sha(out.read_bytes()))
if __name__=='__main__':
    p=argparse.ArgumentParser();s=p.add_subparsers(dest='sub',required=True);f=s.add_parser('freeze')
    for n in ('base','candidate','patch'):f.add_argument(n,type=Path)
    g=s.add_parser('apply')
    for n in ('base','patch','output'):g.add_argument(n,type=Path)
    g.add_argument('--proof-candidate',type=Path)
    a=p.parse_args()
    if a.sub=='freeze':freeze(a.base,a.candidate,a.patch)
    else:apply(a.base,a.patch,a.output,a.proof_candidate)
