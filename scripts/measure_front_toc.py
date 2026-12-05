#!/usr/bin/python3
"""Read the actual office-generated index and its page labels without resaving the book."""
import json,os,sys,time,subprocess,tempfile,unicodedata
from pathlib import Path
import uno
from com.sun.star.beans import PropertyValue
from apply_front_index import ENTRIES
def prop(n,v):
    x=PropertyValue();x.Name=n;x.Value=v;return x
def clean(s):return ''.join(c for c in s if unicodedata.category(c)!='Cf').strip()
labels={clean(label.replace(' — ',': ')):key for _,key,label in ENTRIES}
path=Path(sys.argv[1]).resolve();out=Path(sys.argv[2])
with tempfile.TemporaryDirectory() as profile:
    port=20153
    proc=subprocess.Popen(['libreoffice','-env:UserInstallation='+Path(profile).as_uri(),'--headless','--norestore','--nodefault','--nofirststartwizard',f'--accept=socket,host=localhost,port={port};urp;StarOffice.ComponentContext'],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
    doc=None
    try:
        local=uno.getComponentContext();res=local.ServiceManager.createInstanceWithContext('com.sun.star.bridge.UnoUrlResolver',local)
        for i in range(100):
            try:ctx=res.resolve(f'uno:socket,host=localhost,port={port};urp;StarOffice.ComponentContext');break
            except Exception:time.sleep(.2)
        else:raise RuntimeError('Cannot connect to office layout engine')
        desktop=ctx.ServiceManager.createInstanceWithContext('com.sun.star.frame.Desktop',ctx)
        doc=desktop.loadComponentFromURL(path.as_uri(),'_blank',0,(prop('Hidden',True),prop('ReadOnly',False),prop('UpdateDocMode',3),prop('MacroExecutionMode',4)))
        assert doc is not None
        ixes=doc.getDocumentIndexes()
        matches=[]
        for i in range(ixes.getCount()):
            ix=ixes.getByIndex(i)
            try:
                if ix.getPropertyValue('CreateFromMarks'):matches.append(ix)
            except Exception:pass
        assert matches,'native TC-based index was not imported'
        exact=[]
        for ix in matches:
            ix.update()
            pages={}
            for line in ix.getAnchor().getString().splitlines():
                cells=line.split('\t')
                if len(cells)<2:continue
                label=clean(cells[0]);page=clean(cells[-1])
                if label in labels and page:pages[labels[label]]=page
            if set(pages)==set(labels.values()):exact.append((ix,pages))
        assert len(exact)==1,('Could not resolve the nine preliminary contents entries',[(i.getAnchor().getString()[:1000]) for i in matches])
        ix,pages=exact[0]
        # Confirm all nine internal bookmark destinations physically exist.
        vc=doc.getCurrentController().getViewCursor();physical={}
        marks=doc.getBookmarks()
        for _,key,_ in ENTRIES:
            mark=marks.getByName('FrontIndex'+key)
            vc.gotoRange(mark.getAnchor(),False);physical[key]=vc.getPage()
        ordered=[physical[key] for _,key,_ in ENTRIES]
        assert ordered==sorted(ordered) and min(ordered)>0,physical
        ix.update()
        again={}
        for line in ix.getAnchor().getString().splitlines():
            cells=line.split('\t')
            if len(cells)>1 and clean(cells[0]) in labels:again[labels[clean(cells[0])]]=clean(cells[-1])
        assert pages==again,('pagination changed on refresh',pages,again)
        out.write_text(json.dumps({'engine':'LibreOffice Writer','pages':pages,'physical_pages':physical},ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
        print('Actual preliminary TOC page labels:',pages,'physical destinations:',physical,flush=True)
        doc.close(True);doc=None;desktop.terminate()
    finally:
        if doc is not None:doc.close(True)
        proc.terminate()
