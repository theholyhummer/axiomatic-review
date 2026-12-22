"""Deterministic native-chart refinement; no proof or label text changes."""
from copy import copy, deepcopy
from io import BytesIO
from zipfile import ZipFile, ZIP_DEFLATED
from lxml import etree as E
from re import fullmatch
from repair_ooxml_schema_order import ORDERS, reorder

W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
P='{http://schemas.openxmlformats.org/drawingml/2006/wordprocessingDrawing}'
C='{http://schemas.openxmlformats.org/drawingml/2006/chart}'
S='{http://schemas.openxmlformats.org/spreadsheetml/2006/main}'
A='{http://schemas.openxmlformats.org/drawingml/2006/main}'
EDGES={1:6,2:12}
# Only the ring radius changes; the longest labels retain more horizontal room.
SCALE={1:{6:(.88,.82),8:(.88,.84),11:(.88,.84),14:(.82,.82),17:(.82,.82),20:(.78,.82),23:(.90,.84)},
       2:{12:(.90,.88),15:(.76,.82),18:(.78,.82),21:(.82,.84),24:(.82,.84),27:(.89,.88),30:(.93,.89),33:(.86,.88)}}
def dump(x): return E.tostring(x,encoding='UTF-8',xml_declaration=True,standalone=True)

def set_width(node,n):
    node.set(W+'type','dxa');node.set(W+'w',str(n))

def margins(node, name, left, right, top=0,bottom=0):
    m=node.find(W+name)
    if m is None: m=E.SubElement(node,W+name)
    for k in list(m):m.remove(k)
    for side,amount in [('top',top),('left',left),('bottom',bottom),('right',right)]:
        E.SubElement(m,W+side,{W+'w':str(amount),W+'type':'dxa'})

def frame_xml(payload,i,version=3):
    assert version in (3,4)
    root=E.fromstring(payload)
    dp=next(root.iter(P+'docPr'))
    assert dp.get('name')==f'رسم الجدول {i} إصدار ٢'
    dp.set('name',f'رسم الجدول {i} إصدار '+('٣' if version==3 else '٤'))
    row=root.find(W+'tr');cells=row.findall(W+'tc')
    assert len(cells)==3
    # Explicit cell margins prevent the inner 2-col legend exceeding its host.
    # Center region and displayed chart extent remain exactly the same.
    widths=(1900,6000,1900)
    pr=root.find(W+'tblPr');set_width(pr.find(W+'tblW'),sum(widths))
    margins(pr,'tblCellMar',0,0)
    for col,n in zip(root.find(W+'tblGrid'),widths):col.set(W+'w',str(n))
    for j,(cell,n) in enumerate(zip(cells,widths)):
        cp=cell.find(W+'tcPr');set_width(cp.find(W+'tcW'),n)
        margins(cp,'tcMar',30 if j==0 else 0,30 if j==0 else 0)
    legend=cells[0].find(W+'tbl');lp=legend.find(W+'tblPr')
    assert legend is not None
    lg=(800,1000);set_width(lp.find(W+'tblW'),sum(lg))
    lp.find(W+'jc').set(W+'val','center')
    margins(lp,'tblCellMar',25,25,20,20)
    # Both table-level and cell-level complete borders: no border is inherited
    # from the surrounding invisible frame.
    borders=E.SubElement(lp,W+'tblBorders')
    for side in ('top','left','bottom','right','insideH','insideV'):
        E.SubElement(borders,W+side,{W+'val':'single',W+'sz':'6',W+'color':'595959'})
    for col,n in zip(legend.find(W+'tblGrid'),lg):col.set(W+'w',str(n))
    for tr in legend.findall(W+'tr'):
        for cell,n in zip(tr.findall(W+'tc'),lg):
            cp=cell.find(W+'tcPr');set_width(cp.find(W+'tcW'),n)
            for border in cp.find(W+'tcBorders'):
                border.set(W+'val','single');border.set(W+'sz','6');border.set(W+'color','595959')
    # Charts are installed after the global schema pass, so normalize these
    # property children here as well. Text and chart extent are not modified.
    for el in root.iter():
        if el.tag in ORDERS:reorder(el,ORDERS[el.tag])
    return dump(root)

def series_values(root):
    series=list(root.iter(C+'ser'))
    result=[]
    for ser in series:
        pair=[]
        for tag in ('xVal','yVal'):
            ref=ser.find(C+tag+'/'+C+'numRef')
            pts=list(ref.iter(C+'v')); formula=ref.findtext(C+'f')
            m=fullmatch(r'Data!\$([AB])\$(\d+)(?::\$[AB]\$(\d+))?',formula)
            assert m and len(pts)==int(m[3] or m[2])-int(m[2])+1
            pair.append((pts,[float(t.text) for t in pts],m[1],int(m[2])))
        result.append(pair)
    return result

def chart_refine(payload,i):
    root=E.fromstring(payload); ser=series_values(root); nodes={}
    for k,(sx,sy) in SCALE[i].items():
        x,y=[t[1] for t in ser[k]]
        assert len(x)==len(y)==81
        cx,cy=(min(x)+max(x))/2,(min(y)+max(y))/2
        rx,ry=(max(x)-min(x))/2,(max(y)-min(y))/2
        nodes[k]=(cx,cy,rx,ry,sx,sy)
    def endpoint(xx,yy):
        candidates=sorted((abs(((xx-cx)/rx)**2+((yy-cy)/ry)**2-1),k) for k,(cx,cy,rx,ry,sx,sy) in nodes.items())
        assert candidates[0][0]<1e-10 and candidates[1][0]>1e-3
        k=candidates[0][1];cx,cy,rx,ry,sx,sy=nodes[k]
        return cx+(xx-cx)*sx,cy+(yy-cy)*sy,k
    changed={}
    for j in range(len(ser)):
        points=ser[j]; x,y=[t[1] for t in points]
        if j in nodes:
            cx,cy,rx,ry,sx,sy=nodes[j];xx=[cx+(v-cx)*sx for v in x];yy=[cy+(v-cy)*sy for v in y]
        elif j<EDGES[i]:
            a,b,k=endpoint(x[0],y[0]);c,d,l=endpoint(x[-1],y[-1]);assert k!=l
            # Translate each edge's existing sampled curve by interpolating
            # endpoint changes; both endpoints touch the reduced rings.
            n=len(x)-1
            xx=[v+(a-x[0])*(1-q/n)+(c-x[-1])*q/n for q,v in enumerate(x)]
            yy=[v+(b-y[0])*(1-q/n)+(d-y[-1])*q/n for q,v in enumerate(y)]
            for ex,ey,k in [(xx[0],yy[0],k),(xx[-1],yy[-1],l)]:
                cx,cy,rx,ry,sx,sy=nodes[k];assert abs(((ex-cx)/(rx*sx))**2+((ey-cy)/(ry*sy))**2-1)<1e-9
        else:
            assert len(x)==len(y)==1
            # The prior version used an empirical horizontal offset that is
            # visible as left-of-center in other Word-compatible renderers.
            # Anchor the label in its own ring, keeping typography and y offset.
            k=max(k for k in nodes if k<j)
            cx,cy,rx,ry,sx,sy=nodes[k]
            assert abs(x[0]-cx)<3 and abs(y[0]-cy)<ry
            xx=[cx]; yy=y
        for (pt,old,col,start),vals in zip(points,(xx,yy)):
            for q,(t,v) in enumerate(zip(pt,vals)):
                sv=format(v,'.15g');t.text=sv;changed[f'{col}{start+q}']=sv
    return dump(root),changed

def align_label_text(payload):
    """Explicit center at chart, series and point; preserve the chart series.

    Office scatter charts otherwise fall back to Right (MS-OI29500
    2.1.1456). The previous point and series c:dLblPos were centered but
    chart-level defaults, label-object text properties and script fonts were
    implicit. Avoid absolute chart coordinates or empirical x offsets: they
    diverge in Word-compatible renderers. The manual Factor offset is zero
    relative to the center, rather than an absolute edge location.
    """
    root=E.fromstring(payload)
    scatter=list(root.iter(C+'scatterChart'));assert len(scatter)==1
    chart=scatter[0];assert chart.find(C+'dLbls') is None
    default=E.Element(C+'dLbls')
    chart.insert(chart.index(chart.find(C+'axId')),default)
    # All structural edges/rings remain unlabeled. Their data do not appear.
    for name,val in [('dLblPos','ctr'),('showLegendKey','0'),('showVal','0'),
                     ('showCatName','0'),('showSerName','0'),('showPercent','0'),
                     ('showBubbleSize','0'),('showLeaderLines','0')]:
        E.SubElement(default,C+name,val=val)
    labels=[]
    for ser in chart.findall(C+'ser'):
        dl=ser.find(C+'dLbls')
        if dl is None:continue
        node=dl.find(C+'dLbl');rich=node.find(C+'tx/'+C+'rich')
        assert rich is not None
        label=''.join(t.text or '' for t in rich.iter(A+'t'));assert label
        labels.append(label)
        font=dl.find(C+'txPr');size=font.find('.//'+A+'defRPr').get('sz')
        # Explicit text layout both in the custom run and its series text
        # properties. Preserve native font size and make script font explicit.
        rtl='1' if any('\u0600'<=ch<='\u06ff' for ch in label) else '0'
        for bp in dl.iter(A+'bodyPr'):
            for key,val in dict(anchor='ctr',anchorCtr='1',lIns='0',rIns='0',tIns='0',bIns='0',wrap='none').items():
                bp.set(key,val)
        for pp in dl.iter(A+'pPr'):
            pp.set('algn','ctr');pp.set('rtl',rtl)
        for rp in dl.iter(A+'rPr'):
            rp.set('lang','ar-SA' if rtl=='1' else 'en-US');rp.set('sz',size)
            for tag in ('latin','ea','cs'):
                assert rp.find(A+tag) is None
                E.SubElement(rp,A+tag,typeface='Noto Naskh Arabic')
        for rp in dl.iter(A+'defRPr'):
            rp.set('lang','ar-SA' if rtl=='1' else 'en-US')
            for tag in ('ea','cs'):
                assert rp.find(A+tag) is None
                E.SubElement(rp,A+tag,typeface='Noto Naskh Arabic')
        # Point properties should not have to inherit alignment from the
        # series (especially for mixed Arabic / neutral star characters).
        assert node.find(C+'txPr') is None
        node.insert(node.index(node.find(C+'dLblPos')),deepcopy(font))
        assert node.find(C+'dLblPos').get('val')=='ctr'
        assert dl.find(C+'dLblPos').get('val')=='ctr'
        # Only c:tx is displayed; do not also request the numeric y value.
        node.find(C+'showVal').set('val','0')
        layout=node.find(C+'layout');assert len(layout)==0
        ml=E.SubElement(layout,C+'manualLayout')
        for tag,val in [('xMode','factor'),('yMode','factor'),('x','0'),('y','0')]:
            E.SubElement(ml,C+tag,val=val)
        E.SubElement(dl,C+'showLeaderLines',val='0')
    assert len(labels) in (13,16)
    return dump(root)

def workbook_refine(payload,i,changed,version=3):
    b=BytesIO()
    with ZipFile(BytesIO(payload)) as z,ZipFile(b,'w',compression=ZIP_DEFLATED,compresslevel=6) as out:
        sheet=E.fromstring(z.read('xl/worksheets/sheet1.xml'));seen=set()
        for cell in sheet.iter(S+'c'):
            key=cell.get('r')
            if key in changed:
                cell.find(S+'v').text=changed[key];seen.add(key)
        assert seen==set(changed)
        chart,updated=chart_refine(z.read('xl/charts/chart1.xml'),i)
        assert updated==changed
        if version==4:chart=align_label_text(chart)
        repl={'xl/worksheets/sheet1.xml':dump(sheet),'xl/charts/chart1.xml':chart}
        for item in z.infolist():out.writestr(copy(item),repl.get(item.filename,z.read(item.filename)))
    return b.getvalue()

def refined_asset(asset,version=4):
    """Build deterministic v3/v4 payloads from the pinned version 2."""
    assert version in (3,4)
    b=BytesIO()
    with ZipFile(asset) as z,ZipFile(b,'w',compression=ZIP_DEFLATED,compresslevel=6) as out:
        repl={}
        for i in [1,2]:
            frame=f'frame{i}.xml';path=f'word/charts/qabli-zero-{i}.xml';book=f'word/embeddings/qabli-zero-{i}.xlsx'
            repl[frame]=frame_xml(z.read(frame),i,version)
            repl[path],changed=chart_refine(z.read(path),i)
            if version==4:repl[path]=align_label_text(repl[path])
            repl[book]=workbook_refine(z.read(book),i,changed,version)
        for item in z.infolist():out.writestr(copy(item),repl.get(item.filename,z.read(item.filename)))
    b.seek(0)
    return b
