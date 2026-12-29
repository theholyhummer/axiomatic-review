#!/usr/bin/env python3
"""D1 review helper only. Never updates canonical, never writes network/Git.
Apply the independently checked historical Qabli8 trial ONLY if supplied
full Word exact raw source scope, both neighboring paragraph guards and both
native source notes match historical receipts byte-for-byte. Refuse all
formatting/ID/remap/source drift; D1 must separately approve any rebase.
Requires lxml. Writes a NEW, separate output file only after all checks.
"""
import argparse,collections,copy,hashlib,json,os,re,sys,tempfile,zipfile
from pathlib import Path
from xml.parsers import expat
from lxml import etree

W="http://schemas.openxmlformats.org/wordprocessingml/2006/main"
W14="http://schemas.microsoft.com/office/word/2010/wordml"
M="http://schemas.openxmlformats.org/officeDocument/2006/math"
Q=lambda k:"{"+W+"}"+k
A="{"+W14+"}paraId";ID=Q("id");DOC="word/document.xml";FOOT="word/footnotes.xml";ENDNOTE="word/endnotes.xml"
LEFT="7A77E016";START="6FC8A001";RIGHT="2533AD67"
OLD_LEFT="698557c5a6674ef4484ab3b2686aab0b2d4fffe5adf04208b0cd62d557765704"
OLD_RIGHT="3072fd7d3c2a5d2c05ed296401ccab8c969dffd0c306af4c95718a69062d7b0a"
KNOWN_LATER_Q7_LEFT="5a08b86a8abb194ac889d6fbbc269f332efd24ccf3b740e5ec7af8fb8aee112c"
ARTIFACT_SHA={
 "source_body":"911a1af63a72afdef7793cb9dfad7edb77c0a05b71a6604a8ecb235cdbea63ea",
 "source_notes":"91bee871c035eb3b2d4f7549ae8e33b359a835fc4eef78dab910394d5677181e",
 "final_body":"39b84bacd6c02eacf0a06bc9b6c11441f77c6934d6139c74aa41af4644bb523f",
 "final_notes":"5c8c57cd12b67722d0610f0a74059a0312e0535a874e194a67703d07f4a2b07d"}
EXPECTED_REFS=[["6FC8A006","8960"],["6FC8A031","8961"]]
H=lambda x:hashlib.sha256(x if isinstance(x,bytes) else x.encode()).hexdigest()
JS=lambda x:json.dumps(x,ensure_ascii=False,separators=(",",":"),sort_keys=True)
def require(cond,msg):
    if not cond:raise ValueError(msg)
def xml(data):
    require(b'<!DOCTYPE' not in data.upper(),"DOCTYPE forbidden")
    return etree.fromstring(data,etree.XMLParser(resolve_entities=False,no_network=True,huge_tree=True,remove_blank_text=False))
def wrap(raw,nsmap):
    x=etree.Element("audit_wrapper",nsmap=nsmap)
    opening=etree.tostring(x,encoding="utf-8")
    require(opening.endswith(b'/>'),"namespace wrapper failure")
    return xml(opening[:-2]+b">"+raw+b"</audit_wrapper>")
def literal(p):
    return "".join(n.text or "" for n in p.iter() if n.tag in (Q("t"),Q("delText"),Q("instrText"),"{"+M+"}t"))
def ids(p):return [n.get(A) for n in p.iter(Q("p")) if n.get(A)]
def refs(root,kind=Q("footnoteReference")):
    out=[]
    for n in root.iter(kind):
        a=next((x.get(A) for x in n.iterancestors(Q("p"))),None)
        out.append([a,n.get(ID)])
    return out
def close_tag(data,i):
    q=None
    for j in range(i,len(data)):
        x=data[j]
        if q is not None:
            if x==q:q=None
        elif x in (34,39):q=x
        elif x==62:return j+1
    raise ValueError("unclosed XML tag")
def nodes(data):
    pp=expat.ParserCreate(namespace_separator="}");stack=[];all=[];root=None
    def st(name,attrs):
        nonlocal root
        start=pp.CurrentByteIndex;end=close_tag(data,start)
        n={"name":name,"start":start,"end":None,"selfclosing":data[start:end].rstrip().endswith(b'/>'),"open_end":end,"attrs":dict(attrs),"children":[],"parent":stack[-1] if stack else None}
        if stack:stack[-1]["children"].append(n)
        else:root=n
        stack.append(n);all.append(n)
    def en(name):
        n=stack.pop()
        require(n["name"]==name,"XML nesting error")
        n["end"]=n["open_end"] if n["selfclosing"] else close_tag(data,pp.CurrentByteIndex)
    pp.StartElementHandler=st;pp.EndElementHandler=en;pp.Parse(data,True)
    return root,all
def raw(data,n):return data[n["start"]:n["end"]]
def native_anchor(n):return n["attrs"].get(W14+"}paraId")
def doc_bounds(data):
    # Streaming Expat only retains direct body block offsets and target counts.
    pp=expat.ParserCreate(namespace_separator="}")
    depth=0;bodydepth=None;bodycount=0;blocks=[];active=None;counts=collections.Counter();nsmap={}
    def ns(prefix,uri):
        if depth==0:nsmap[prefix]=uri
    def st(name,attrs):
        nonlocal depth,bodydepth,bodycount,active
        depth+=1
        if name==W+"}body":
            bodycount+=1;bodydepth=depth
        elif bodydepth is not None and depth==bodydepth+1:
            pos=pp.CurrentByteIndex;end=close_tag(data,pos)
            active={"name":name,"start":pos,"open_end":end,"selfclosing":data[pos:end].rstrip().endswith(b'/>'),"attrs":dict(attrs)}
            blocks.append(active)
        if name==W+"}p" and attrs.get(W14+"}paraId") in (LEFT,START,RIGHT):
            counts[attrs[W14+"}paraId"]]+=1
    def en(name):
        nonlocal depth,bodydepth,active
        if bodydepth is not None and depth==bodydepth+1:
            active["end"]=active["open_end"] if active["selfclosing"] else close_tag(data,pp.CurrentByteIndex);active=None
        if bodydepth is not None and depth==bodydepth:bodydepth=None
        depth-=1
    pp.StartNamespaceDeclHandler=ns;pp.StartElementHandler=st;pp.EndElementHandler=en;pp.Parse(data,True)
    require(bodycount==1,"one native Word body required")
    loc={}
    for aid in (LEFT,START,RIGHT):
        ms=[n for n in blocks if n["name"]==W+"}p" and native_anchor(n)==aid]
        require(counts[aid]==1 and len(ms)==1,"missing/duplicate/non-top-level boundary "+aid)
        loc[aid]=ms[0]
    l,s,r=(blocks.index(loc[k]) for k in (LEFT,START,RIGHT))
    require(l+1==s<r,"Q8 exact adjacent left boundary/order mismatch")
    lo,hi=loc[START]["start"],loc[RIGHT]["start"]
    require(loc[LEFT]["end"]==lo,"extra native bytes between left delimiter and Q8")
    require(blocks[r-1]["end"]==hi,"extra native bytes before right delimiter")
    px={k:wrap(raw(data,loc[k]),nsmap)[0] for k in (START,RIGHT)}
    visible=lambda p:"".join(n.text or "" for n in p.iter(Q("t"))).strip()
    require(visible(px[START]) in {"قبلي ٨","قبلي 8"} and visible(px[RIGHT])=="الباب الأول","boundary title mismatch")
    return lo,hi,loc,nsmap
def note_nodes(data):
    rt,all=nodes(data);out={}
    require(rt["name"]==W+"}footnotes","footnotes XML root mismatch")
    for n in rt["children"]:
        if n["name"]!=W+"}footnote":continue
        i=n["attrs"].get(W+"}id");require(i is not None and i not in out,"duplicate/missing native footnote ID")
        out[i]=n
    return out
def note_fragments(data,nsmap):
    x=wrap(data,nsmap);out={}
    # Obtain exact fragment positions using synthetic wrapper; no reserialization.
    wrapper=etree.tostring(etree.Element("audit_wrapper",nsmap=nsmap),encoding="utf-8")
    prefix=wrapper[:-2]+b">";tail=b"</audit_wrapper>";rt,_=nodes(prefix+data+tail)
    for n in rt["children"]:
        require(n["name"]==W+"}footnote","non-footnote in scoped note extract")
        i=n["attrs"].get(W+"}id");require(i and i not in out,"duplicate scoped note")
        out[i]=data[n["start"]-len(prefix):n["end"]-len(prefix)]
    return out
def parse_package(parts):
    parsed={}
    for name,p in parts.items():
        if name.endswith((".xml",".rels")):parsed[name]=xml(p)
    for must in ("[Content_Types].xml","_rels/.rels",DOC,FOOT,"word/_rels/document.xml.rels"):
        require(must in parsed,"missing Word OPC/XML member "+must)
    require(parsed[DOC].tag==Q("document") and parsed[FOOT].tag==Q("footnotes"),"invalid Word document/footnotes root")
    ars={};allrefs={FOOT:[],ENDNOTE:[]}
    for name,r in parsed.items():
        if not name.startswith("word/"):continue
        pids=ids(r)
        if pids:
            require(len(pids)==len(set(pids)),"duplicate paragraph ID in "+name);ars[name]=pids
        for kind,npart in ((Q("footnoteReference"),FOOT),(Q("endnoteReference"),ENDNOTE)):
            allrefs[npart].extend([[name,*x] for x in refs(r,kind)])
    note_order={}
    for part,kind in ((FOOT,Q("footnote")),(ENDNOTE,Q("endnote"))):
        rr=parsed.get(part)
        rows=[n.get(ID) for n in rr if n.tag==kind] if rr is not None else []
        require(len(rows)==len(set(rows)) and None not in rows,"duplicate/malformed note record "+part)
        require(all(x[-1] in rows for x in allrefs[part]),"dangling note reference "+part)
        note_order[part]=rows
    return ars,allrefs,note_order
def read_zip(path):
    with zipfile.ZipFile(path) as z:
        names=z.namelist();require(len(names)==len(set(names)),"duplicate ZIP member")
        require(z.testzip() is None,"ZIP CRC failure")
        return {k:z.read(k) for k in names},[copy.copy(i) for i in z.infolist()],z.comment
def atomic_new_zip(output,parts,infos,comment):
    output=Path(output);fd,tmp=tempfile.mkstemp(prefix=".q8-review-",suffix=".docx",dir=output.parent);os.close(fd)
    try:
        with zipfile.ZipFile(tmp,"w") as z:
            z.comment=comment
            for i in infos:z.writestr(copy.copy(i),parts[i.filename])
        check,ii,co=read_zip(tmp)
        require(list(check)==list(parts) and check==parts and co==comment,"output ZIP readback mismatch")
        os.link(tmp,output)  # refuses overwrite, even if concurrent
    finally:
        if os.path.exists(tmp):os.unlink(tmp)
def run(args,report):
    base=Path(args.base).resolve();out=Path(args.output).resolve();rp=Path(args.report).resolve()
    srcs={k:Path(getattr(args,k)).resolve() for k in ARTIFACT_SHA}
    require(base.is_file() and base!=out and base!=rp and out!=rp,"base/output/report must be separate")
    require(out not in srcs.values() and rp not in srcs.values(),"output/report must not overwrite artifacts")
    require(not out.exists() and not rp.exists() and out.parent.is_dir() and rp.parent.is_dir(),"new output/report path required")
    require(re.fullmatch(r"[0-9a-f]{64}",args.base_sha256),"caller must supply full exact lowercase base SHA256")
    report["caller_base_sha256"]=args.base_sha256;report["observed_base_sha256"]=H(base.read_bytes())
    require(report["observed_base_sha256"]==args.base_sha256,"caller base SHA mismatch")
    art={k:p.read_bytes() for k,p in srcs.items()}
    for k,data in art.items():require(H(data)==ARTIFACT_SHA[k],"artifact hash mismatch "+k)
    parts,infos,comment=read_zip(base)
    require(DOC in parts and FOOT in parts,"base Word lacks document/footnotes")
    data=parts[DOC];notes=parts[FOOT];lo,hi,loc,doc_nsmap=doc_bounds(data)
    obs=data[lo:hi];l=H(raw(data,loc[LEFT]));r=H(raw(data,loc[RIGHT]))
    current_scope=wrap(obs,doc_nsmap)
    report["source_observed"]={"scope_sha256":H(obs),"scope_expected":ARTIFACT_SHA["source_body"],"left_sha256":l,"left_expected":OLD_LEFT,"right_sha256":r,"right_expected":OLD_RIGHT,"actual_q8_note_refs":refs(current_scope),"expected_q8_note_refs":EXPECTED_REFS,"known_later_D1_Q7_left_guard":KNOWN_LATER_Q7_LEFT,"left_matches_known_later_Q7_guard":l==KNOWN_LATER_Q7_LEFT}
    require(obs==art["source_body"] and l==OLD_LEFT and r==OLD_RIGHT,"HOLD: historical Q8 or exact adjacent delimiter bytes differ; no automatic rebase")
    require(refs(current_scope)==EXPECTED_REFS,"HOLD: historical note ID/reference mapping differs")
    left_frag=wrap(art["final_body"],doc_nsmap)
    require(ids(left_frag)==ids(current_scope) and len(ids(current_scope))==117,"trial anchor order differs")
    require(refs(left_frag)==EXPECTED_REFS,"trial note references differ")
    nsmap=xml(notes).nsmap;nn=note_nodes(notes);snotes=note_fragments(art["source_notes"],nsmap);fnotes=note_fragments(art["final_notes"],nsmap)
    require(list(snotes)==list(fnotes)==["8960","8961"] and snotes["8960"]==fnotes["8960"],"historical note artifact ordering/content mismatch")
    found={k:H(raw(notes,nn[k])) if k in nn else None for k in snotes}
    report["note_guard"]={"expected":{k:H(v) for k,v in snotes.items()},"observed":found}
    require(all(k in nn and raw(notes,nn[k])==v for k,v in snotes.items()),"HOLD: source native note IDs or raw XML remapped/changed")
    require(nn["8960"]["start"]<nn["8961"]["start"],"historical two note records reordered")
    anchors0,refs0,order0=parse_package(parts)
    for k,aid in (("8960","6FC8A006"),("8961","6FC8A031")):
        needrefs=[[part,a,i] for part,a,i in refs0[FOOT] if i==k]
        require(needrefs==[[DOC,aid,k]],"historical scoped footnote also referenced elsewhere or missing "+k)
    newdoc=data[:lo]+art["final_body"]+data[hi:]
    n=nn["8961"];a,b=n["start"],n["end"]
    newnotes=notes[:a]+fnotes["8961"]+notes[b:]
    changed=dict(parts);changed[DOC]=newdoc;changed[FOOT]=newnotes
    anchors1,refs1,order1=parse_package(changed)
    require(anchors0==anchors1 and refs0==refs1 and order0==order1,"full package native anchor/reference/note order changed")
    n2=note_nodes(newnotes)
    require(list(n2)==list(nn) and all(raw(notes,nn[k])==raw(newnotes,n2[k]) for k in nn if k!="8961"),"unapproved footnote XML drift")
    require(raw(newnotes,n2["8961"])==fnotes["8961"],"final note record bytes not exact")
    lo2,hi2,loc2,doc2=doc_bounds(newdoc)
    require(newdoc[lo2:hi2]==art["final_body"] and newdoc[:lo2]==data[:lo] and newdoc[hi2:]==data[hi:],"outside Q8 document bytes changed")
    require(newdoc[:lo2]+art["source_body"]+newdoc[hi2:]==data,"document inverse raw bytes mismatch")
    require(newnotes[:n2["8961"]["start"]]+snotes["8961"]+newnotes[n2["8961"]["end"]:]==notes,"footnote inverse raw bytes mismatch")
    require([k for k in parts if parts[k]!=changed[k]]==[k for k in parts if k in (DOC,FOOT)],"unexpected ZIP member change")
    # Verify base still has same SHA immediately before output creation.
    require(H(base.read_bytes())==args.base_sha256,"base changed during review")
    atomic_new_zip(out,changed,infos,comment)
    report.update({"status":"EXACT HISTORICAL PATCH IN SEPARATE REVIEW COPY; NOT CANONICAL OR RELEASE","currentness_attested_by_caller_sha_only":True,"output_sha256":H(out.read_bytes()),"output_bytes":out.stat().st_size,"source_scope_sha256":H(obs),"final_scope_sha256":H(art["final_body"]),"document_member_sha256":{"before":H(data),"after":H(newdoc)},"footnotes_member_sha256":{"before":H(notes),"after":H(newnotes)},"raw_inverse_exact":{"document":True,"footnotes":True},"body_scope_anchors":117,"all_native_anchor_order_exact":True,"whole_note_reference_order_exact":True,"all_note_record_order_exact":True,"all_xml_parts_parse":True,"unchanged_member_payloads_exact":True,"all_member_sha256":{"before":{k:H(v) for k,v in parts.items()},"after":{k:H(v) for k,v in changed.items()}},"note_8961_exact_scoped_replacement_sha256":{"before":H(snotes["8961"]),"after":H(fnotes["8961"])},"limits":["No automatic rebase; no scientific/model/visual validity or publishing permission; D1 must independently review and run mandatory continuity gate and all other gates."]})
def main():
    p=argparse.ArgumentParser(description=__doc__)
    for x in ("base","base-sha256","output","report","source-body","source-notes","final-body","final-notes"):p.add_argument("--"+x,required=True)
    args=p.parse_args();report={"status":"HOLD","output_written":False}
    rp=Path(args.report).resolve();out=Path(args.output).resolve()
    # Fail before touching any existing paths, including failure report.
    if rp.exists() or rp==out or rp==Path(args.base).resolve() or rp in [Path(getattr(args,k)).resolve() for k in ARTIFACT_SHA]:
        print("HOLD unsafe/existing report path",file=sys.stderr);return 2
    try:run(args,report);report["output_written"]=True;rc=0
    except Exception as e:report["status"]="HOLD — no approved application";report["error"]=str(e);rc=2
    if rp.parent.is_dir():
        with rp.open("x",encoding="utf-8") as f:json.dump(report,f,ensure_ascii=False,indent=2);f.write("\n")
    else:print(json.dumps(report,ensure_ascii=False),file=sys.stderr)
    print(json.dumps({k:v for k,v in report.items() if k!="all_member_sha256"},ensure_ascii=False,indent=2))
    return rc
if __name__=="__main__":sys.exit(main())
