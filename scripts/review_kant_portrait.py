"""Native compact title-page layout and author-supplied corrected Braille portrait."""
from pathlib import Path
from copy import deepcopy
from lxml import etree as E
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
X='{http://www.w3.org/XML/1998/namespace}'
PID='700B5015'
SPACER='700B5016'
SOURCE=Path(__file__).resolve().parents[1]/'review/kant-braille-portrait.txt'
# Only the page's existing spacer/line spacing and the existing list's two widths change.
# Each tuple is (line twips, before twips, after twips).
OLD={'22DA8C88':(280,0,0),'700B5001':(280,0,0),'700B5002':(252,0,0),
     '700B5003':(252,0,80),'700B5004':(252,0,360),
     **{f'700B50{i:02X}':(252,0,60) for i in range(5,17)},
     '700B5011':(252,520,140),'700B5012':(252,0,120),'700B5013':(252,0,0)}
NEW={'22DA8C88':(80,0,0),'700B5001':(120,0,0),'700B5002':(1080,0,60),
     '700B5003':(540,0,60),'700B5004':(380,0,200),
     **{f'700B50{i:02X}':(460,0,40) for i in range(5,17)},
     '700B5011':(380,80,80),'700B5012':(440,0,80),'700B5013':(340,0,0)}
def add(p,t,**a):return E.SubElement(p,W+t,{W+k:str(v) for k,v in a.items()})
def text(p):return ''.join(n.text or '' for n in p.iter(W+'t'))
def canon(p):return E.tostring(p,method='c14n',exclusive=True)
def paragraph():
    lines=SOURCE.read_text(encoding='utf-8').splitlines()
    assert len(lines)==24 and all(len(l)==51 and all(0x2800<=ord(c)<=0x28ff for c in l) for l in lines)
    p=E.Element(W+'p',{A:PID},nsmap={'w':W[1:-1],'w14':A[1:A.index('}')]})
    pp=add(p,'pPr');add(pp,'pStyle',val='Normal');add(pp,'keepNext',val=0);add(pp,'keepLines',val=1)
    add(pp,'widowControl',val=0);add(pp,'bidi',val=0);add(pp,'snapToGrid',val=0)
    add(pp,'spacing',line=190,lineRule='exact',before=200,after=0)
    add(pp,'ind',left=0,right=0,firstLine=0);add(pp,'jc',val='center');add(pp,'outlineLvl',val=9)
    r=add(p,'r');rp=add(r,'rPr')
    add(rp,'rFonts',ascii='DejaVu Sans',hAnsi='DejaVu Sans',cs='DejaVu Sans',eastAsia='DejaVu Sans')
    add(rp,'b',val=0);add(rp,'bCs',val=0);add(rp,'color',val='000000');add(rp,'spacing',val=0)
    add(rp,'w',val=80);add(rp,'sz',val=17);add(rp,'szCs',val=17);add(rp,'rtl',val=0)
    for i,l in enumerate(lines):
        if i:add(r,'br')
        t=add(r,'t');t.set(X+'space','preserve');t.text=l
    return p
def separator():
    p=E.Element(W+'p',{A:SPACER},nsmap={'w':W[1:-1],'w14':A[1:A.index('}')]})
    pp=add(p,'pPr');add(pp,'pStyle',val='Normal');add(pp,'keepNext',val=1);add(pp,'keepLines',val=1)
    add(pp,'bidi',val=0);add(pp,'snapToGrid',val=0);add(pp,'spacing',line=120,lineRule='exact',before=0,after=0)
    add(pp,'ind',left=0,right=0,firstLine=0);add(pp,'jc',val='center')
    return p
def frame():
    t=E.Element(W+'tbl',nsmap={'w':W[1:-1]})
    pr=add(t,'tblPr');add(pr,'tblW',type='dxa',w=9600);add(pr,'jc',val='center')
    bd=add(pr,'tblBorders')
    for side in ('top','left','bottom','right'):add(bd,side,val='single',sz=4,space=0,color='000000')
    for side in ('insideH','insideV'):add(bd,side,val='nil')
    add(pr,'tblLayout',type='fixed');m=add(pr,'tblCellMar')
    for side in ('top','left','bottom','right'):add(m,side,w=140 if side in ('top','bottom') else 220,type='dxa')
    add(pr,'tblCaption',val='KantEpigraphFrame')
    grid=add(t,'tblGrid');add(grid,'gridCol',w=9600)
    tr=add(t,'tr');tp=add(tr,'trPr');add(tp,'cantSplit')
    cell=add(tr,'tc');cp=add(cell,'tcPr');add(cp,'tcW',type='dxa',w=9600);add(cp,'vAlign',val='center')
    return t,cell
def frame_nodes(m,body):
    q=[m[k] for k in ('700B5011','700B5012','700B5013')]
    cp=q[0].getparent()
    assert cp.tag==W+'tc' and all(p.getparent() is cp for p in q)
    assert [x for x in cp if x.tag!=W+'tcPr']==q
    t=cp.getparent().getparent();assert t.getparent() is body
    shell=deepcopy(t);cell=shell.find(W+'tr/'+W+'tc')
    for x in list(cell):
        if x.tag==W+'p':cell.remove(x)
    assert canon(shell)==canon(frame()[0]),'epigraph frame drift'
    return t,q

def anchors(root):
    b=root.find(W+'body');keys=set(OLD)|{PID,SPACER,'700B5014'};m={}
    for p in b.iter(W+'p'):
        k=p.get(A)
        if k not in keys:continue
        assert k not in m,k
        m[k]=p
    assert set(m)-{PID,SPACER}==keys-{PID,SPACER}
    ref=m['700B5013'];end=m['700B5014']
    assert end.getparent() is b
    assert text(ref)=='Immanuel Kant — Kritik der reinen Vernunft, A 832 / B 860'
    assert text(m['700B5011'])=='„Weil die systematische Einheit dasjenige ist, was gemeine Erkenntnis allererst zur Wissenschaft, d. i. aus einem bloßen Aggregat derselben ein System macht, …“'
    assert text(m['700B5012'])=='«لأن الوحدة النسقية هي التي ترتقي بالمعرفة العادية إلى مرتبة العلم، أي تجعل من مجرد تجمعها سيستمًا…»'
    assert not text(end)
    return m
def geometry(m,*,new=False,change=False):
    target=OLD if new else NEW
    current=NEW if new else OLD
    rule='exact' if new else 'auto'
    for k,vals in current.items():
        p=m[k];sp=p.find(W+'pPr/'+W+'spacing')
        assert tuple(int(sp.get(W+v)) for v in ('line','before','after'))==vals,(k,dict(sp.attrib),vals)
        assert sp.get(W+'lineRule')==rule
        if change:
            for j,v in enumerate(('line','before','after')):sp.set(W+v,str(target[k][j]))
            sp.set(W+'lineRule','auto' if new else 'exact')
    t=next(p for p in m['700B5005'].iterancestors(W+'tbl'))
    rows=t.findall(W+'tr');assert len(rows)==6
    child_ids=[p.get(A) for p in t.iter(W+'p')];assert child_ids==[f'700B50{i:02X}' for i in range(5,17)]
    width=(9100,8200,900) if new else (7013,6264,749)
    nxt=(7013,6264,749) if new else (9100,8200,900)
    w=t.find(W+'tblPr/'+W+'tblW');grid=t.find(W+'tblGrid');assert len(grid)==2
    assert w.get(W+'type')=='dxa' and int(w.get(W+'w'))==width[0]
    assert [int(q.get(W+'w')) for q in grid]==list(width[1:])
    if change:
        w.set(W+'w',str(nxt[0]))
        for q,v in zip(grid,nxt[1:]):q.set(W+'w',str(v))
    for row in rows:
        cells=row.findall(W+'tc');assert len(cells)==2
        widths=[c.find(W+'tcPr/'+W+'tcW') for c in cells]
        assert all(q.get(W+'type')=='dxa' for q in widths)
        assert [int(q.get(W+'w')) for q in widths]==list(width[1:])
        if change:
            for q,v in zip(widths,nxt[1:]):q.set(W+'w',str(v))
def verify(root):
    m=anchors(root);p=m.get(PID)
    if p is None:
        assert SPACER not in m
        return 0
    t,_=frame_nodes(m,root.find(W+'body'))
    assert p.getprevious() is t and p.getnext() is m['700B5014']
    spacer=m[SPACER];assert spacer.getnext() is t and canon(spacer)==canon(separator())
    assert spacer.getprevious().tag==W+'tbl'
    assert canon(p)==canon(paragraph()),'portrait XML differs'
    geometry(m,new=True)
    return 1
def apply(root,*,reverse=False):
    m=anchors(root);p=m.get(PID)
    if p is not None:
        assert verify(root)==1
        if not reverse:return 0
        geometry(m,new=True,change=True)
        b=root.find(W+'body');t,q=frame_nodes(m,b)
        i=b.index(t)
        for j,x in enumerate(q):b.insert(i+j,x)
        b.remove(t);b.remove(p);b.remove(m[SPACER])
        return 1
    assert SPACER not in m
    if reverse:return 0
    b=root.find(W+'body');q=[m[k] for k in ('700B5011','700B5012','700B5013')]
    assert all(x.getparent() is b for x in q)
    assert q[0].getnext() is q[1] and q[1].getnext() is q[2] and q[2].getnext() is m['700B5014']
    geometry(m,new=False,change=True)
    t,cell=frame();i=b.index(q[0]);b.insert(i,separator());b.insert(i+1,t)
    for x in q:cell.append(x)
    t.addnext(paragraph());assert verify(root)==1
    return 1
