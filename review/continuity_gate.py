#!/usr/bin/env python3
"""Fail-closed manuscript continuity gate. Python standard library only.
Snapshot normalized text (digit values retained), native stable anchor IDs, ordered
unanchored textual rows, note bodies, note-reference target text, and media bytes.
A transition requires a separately approved list of exact before/after hashes.
Never writes a Word document. Missing anchors, new anchors, reorder, edits,
unanchored or note/media drift are hard failures unless explicitly receipted.
"""
import argparse,collections,hashlib,json,re,sys,zipfile,xml.etree.ElementTree as ET
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
D=str.maketrans('٠١٢٣٤٥٦٧٨٩۰۱۲۳۴۵۶۷۸۹','01234567890123456789')
H=lambda s:hashlib.sha256(s if isinstance(s,bytes) else s.encode()).hexdigest()
J=lambda v:json.dumps(v,ensure_ascii=False,separators=(',',':'),sort_keys=True)
def digest(v):return H(J(v))
def text(p):return ''.join(n.text or '' for n in p.iter() if n.tag in (W+'t',M+'t',W+'instrText')).translate(D)
def math(p):
    def tree(e):return [e.tag,sorted(e.attrib.items()),(e.text or '').translate(D),[tree(q) for q in e]]
    return [digest(tree(x)) for x in p.iter(M+'oMath')]
def snapshot(filename):
    z=zipfile.ZipFile(filename); anchors={}; order=[]; unanchored=[]; math_events=[]; note_rows={}; note_targets=[]; other={}
    parts=sorted(n for n in z.namelist() if re.fullmatch(r'word/(document|footnotes|endnotes|header[^/]*|footer[^/]*)\.xml',n))
    for part in parts:
        root=ET.fromstring(z.read(part))
        for n in root:
            if n.tag not in (W+'footnote',W+'endnote'):continue
            k=part+':'+n.attrib[W+'id']
            note_rows[k]=digest([text(p) for p in n.iter(W+'p')])
    for part in parts:
        root=ET.fromstring(z.read(part))
        for p in root.iter(W+'p'):
            a=p.attrib.get(W14+'paraId'); t=text(p); ref=[]
            for n in p.iter():
                if n.tag in (W+'footnoteReference',W+'endnoteReference'):
                    target='word/'+('footnotes' if n.tag==W+'footnoteReference' else 'endnotes')+'.xml:'+n.attrib[W+'id']
                    if target not in note_rows:raise ValueError('Missing note '+target)
                    ref.append(note_rows[target])
            events=math(p); math_events+=events
            h=digest([t,ref,events])
            if a:
                key=part+':'+a
                if key in anchors:raise ValueError('Duplicate paraId '+key)
                anchors[key]=h;order.append(key)
            elif t or ref or events:unanchored.append([part,h])
            if ref:note_targets.extend(ref)
        # Native field instruction and bookmark identities are independently locked.
        other[part]=digest([(n.tag,n.text or '',sorted(n.attrib.items())) for n in root.iter() if n.tag in (W+'bookmarkStart',W+'bookmarkEnd',W+'fldChar',W+'instrText')])
    media={n:H(z.read(n)) for n in z.namelist() if n.startswith('word/media/') and not n.endswith('/')}
    return {'version':1,'sha256':H(open(filename,'rb').read()),'anchors':anchors,'order':order,'unanchored':digest(unanchored),'math':digest(math_events),'note_texts':digest(sorted(note_rows.values())),'note_targets':digest(note_targets),'native_fields':digest(other),'media':media}
def diff(a,b):
    keys=set(a['anchors'])|set(b['anchors']); changes={k:[a['anchors'].get(k),b['anchors'].get(k)] for k in sorted(keys) if a['anchors'].get(k)!=b['anchors'].get(k)}
    common=set(a['anchors'])&set(b['anchors'])
    if [k for k in a['order'] if k in common]!=[k for k in b['order'] if k in common]:changes['@existing_order']=[digest(a['order']),digest(b['order'])]
    for k in ['unanchored','math','note_texts','note_targets','native_fields','media']:
        if a[k]!=b[k]:changes['@'+k]=[digest(a[k]),digest(b[k])]
    return changes
def main():
    p=argparse.ArgumentParser();p.add_argument('mode',choices=['snapshot','diff','gate']);p.add_argument('before');p.add_argument('after',nargs='?');p.add_argument('--approved');p.add_argument('--output');q=p.parse_args()
    def load(f):return json.load(open(f)) if f.endswith('.json') else snapshot(f)
    a=load(q.before)
    if q.mode=='snapshot':result=a
    else:
        b=load(q.after);actual=diff(a,b);result={'before_sha':a['sha256'],'after_sha':b['sha256'],'changes':actual}
        if q.mode=='gate':
            approved=json.load(open(q.approved));assert approved['before_sha']==a['sha256'] and approved['after_sha']==b['sha256']
            wanted={};ids=set()
            for item in approved['operations']:
                op=item['operation_id'];key=item['key'];assert re.fullmatch(r'D[12][-_][A-Z0-9_-]+',op),op
                assert op not in ids and key not in wanted and item.get('evidence'),(op,key)
                ids.add(op);wanted[key]=[item['before'],item['after']]
            result['unexpected']={k:v for k,v in actual.items() if wanted.get(k)!=v}
            result['missing_or_stale']={k:v for k,v in wanted.items() if actual.get(k)!=v}
            result['pass']=not result['unexpected'] and not result['missing_or_stale']
    out=json.dumps(result,ensure_ascii=False,indent=2)
    if q.output:open(q.output,'w').write(out+'\n')
    else:print(out)
    if q.mode=='gate' and not result['pass']:sys.exit(2)
if __name__=='__main__':main()
