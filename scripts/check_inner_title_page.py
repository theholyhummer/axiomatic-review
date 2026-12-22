#!/usr/bin/env python3
from zipfile import ZipFile
from lxml import etree as E
from pathlib import Path
import argparse,json,hashlib,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import repair_inner_title_page as R
W=R.W;W14=R.W14;DOC=R.DOC

def text(p):return ''.join(x.text or '' for x in p.iter(W+'t')).strip()
def run_font_size(p):
    vals=[]
    for r in p.iter(W+'r'):
        rp=r.find(W+'rPr')
        if rp is None:continue
        rf=rp.find(W+'rFonts');sz=rp.find(W+'sz');it=rp.find(W+'i');rtl=rp.find(W+'rtl')
        b=rp.find(W+'b');bcs=rp.find(W+'bCs')
        vals.append((rf.get(W+'cs') if rf is not None else None,int(sz.get(W+'val'))/2 if sz is not None else None,it.get(W+'val') if it is not None else None,rtl.get(W+'val') if rtl is not None else None,b.get(W+'val') if b is not None else None,bcs.get(W+'val') if bcs is not None else None))
    return vals

def main():
    ap=argparse.ArgumentParser();ap.add_argument('docx');ap.add_argument('--report',required=True);a=ap.parse_args()
    with ZipFile(a.docx) as z:
        root=E.fromstring(z.read(DOC),E.XMLParser(huge_tree=True))
        from review_title_list import verify as verify_title_list, IDS as TITLE_LIST_IDS
        title_list=verify_title_list(root)
        seen={};lotus=[];jannat=[];chapter_label_specs=[]
        chapter_label_ids={'700B5005','700B5007','700B5009','700B500B','700B500D','700B500F'}
        for p in root.iter(W+'p'):
            pid=p.get(W14+'paraId') or ''
            if not pid.startswith(R.TITLE_PREFIX):continue
            t=text(p);spec=R.spec_for(pid,t)
            if spec is None:continue
            vals=run_font_size(p);assert vals,(pid,t)
            font,size,italic,rtl,align,after,before=spec
            for f,s,i,rr,b,bcs in vals:
                assert f==font,(pid,t,f,font)
                assert s==size,(pid,t,s,size)
                if italic:assert i in ('1','true','on'),(pid,t,i)
                else:assert i in ('0','false','off'),(pid,t,i)
                assert b in ('0','false','off'),(pid,t,'bold',b)
                assert bcs in ('0','false','off'),(pid,t,'boldCs',bcs)
            if title_list and pid in TITLE_LIST_IDS:align="start" if TITLE_LIST_IDS.index(pid)%2==0 else "center"
            pp=p.find(W+'pPr');jc=pp.find(W+'jc');assert jc is not None and jc.get(W+'val')==align,(pid,t)
            seen[t]=(font,size)
            if pid in chapter_label_ids:chapter_label_specs.append((font,size))
            lotus.extend(x for x in vals if x[0]=='Lotus Light')
            jannat.extend(x for x in vals if x[0]=='A Jannat LT')
        assert len(seen)==18,(len(seen),sorted(seen))
        assert not lotus and not jannat,(lotus,jannat)
        assert len(chapter_label_specs)==6,chapter_label_specs
        assert len(set(chapter_label_specs))==1,chapter_label_specs
    result={'status':'verified','styled_elements':len(seen),'lotus_on_inner_title':0,'a_jannat_on_inner_title':0,'chapter_labels_uniform_regular':True,'sha256':hashlib.sha256(Path(a.docx).read_bytes()).hexdigest()}
    Path(a.report).write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(json.dumps(result,ensure_ascii=False))
if __name__=='__main__':main()
