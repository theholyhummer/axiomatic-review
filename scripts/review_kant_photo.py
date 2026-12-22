"""Replace the older Braille portrait with the exact author-supplied JPEG in native Word."""
from copy import copy
from pathlib import Path
from io import BytesIO
from zipfile import ZipFile
from lxml import etree as E
import base64,hashlib
from review_kant_portrait import W,A,PID,paragraph as braille,verify as verify_braille
from review_intro_drop_cap import normalized
R='{http://schemas.openxmlformats.org/officeDocument/2006/relationships}'
REL='{http://schemas.openxmlformats.org/package/2006/relationships}'
WP='{http://schemas.openxmlformats.org/drawingml/2006/wordprocessingDrawing}'
D='{http://schemas.openxmlformats.org/drawingml/2006/main}'
PIC='{http://schemas.openxmlformats.org/drawingml/2006/picture}'
CT='{http://schemas.openxmlformats.org/package/2006/content-types}'
DOC='word/document.xml';RELS='word/_rels/document.xml.rels'
MEDIA='word/media/kant-statue-user.jpg';TARGET='media/kant-statue-user.jpg';RID='rIdKantStatueUserPhoto';SPACER='700B5017'
SOURCE=Path(__file__).resolve().parents[1]/'assets/kant-statue-user.jpg.b64'
FRAME_MEDIA='word/media/kant-botanical-frame-user.png';FRAME_TARGET='media/kant-botanical-frame-user.png';FRAME_RID='rIdKantBotanicalFrame'
FRAME_SOURCE=SOURCE.with_name('kant-botanical-frame-user.png.b64')
VECTOR_MEDIA='word/media/kant-botanical-vector.png';VECTOR_TARGET='media/kant-botanical-vector.png';VECTOR_RID='rIdKantBotanicalVector'
VECTOR_SOURCE=SOURCE.with_name('kant-botanical-vector.png.b64')
VECTOR_SHA='4467adafc5de60ca57a75501e1f999f34a21769e176f43c07aa97f0d2bbfac22'
def bytes_vector():
    b=base64.b64decode(VECTOR_SOURCE.read_text().strip(),validate=True)
    assert len(b)==245137 and hashlib.sha256(b).hexdigest()==VECTOR_SHA
    return b
FRAME_SHA='c9e7fba4f3856bad56970139d384af87bf2c0bbfced554a11d3f78156a17ce2a'
def bytes_frame():
    b=base64.b64decode(FRAME_SOURCE.read_text().strip(),validate=True)
    assert len(b)==202693 and hashlib.sha256(b).hexdigest()==FRAME_SHA
    return b
SHA='ecdf66586c91a0ebfb05cff5724a9bf6e6298f157563bafdf80be2c674e75146'
def bytes_photo():
    b=base64.b64decode(SOURCE.read_text().strip(),validate=True)
    assert len(b)==46478 and hashlib.sha256(b).hexdigest()==SHA
    assert b[:2]==b'\xff\xd8'
    return b
def add(x,ns,name,attributes=None):return E.SubElement(x,ns+name,attributes or {})
def w(x,t,**attrs):return add(x,W,t,{W+k:str(v) for k,v in attrs.items()})
def canon(x):return E.tostring(x,method='c14n',exclusive=True)
def photo_para():
    ns={'w':W[1:-1],'w14':A[1:A.index('}')],'r':R[1:-1],'wp':WP[1:-1],'a':D[1:-1],'pic':PIC[1:-1]}
    p=E.Element(W+'p',{A:PID},nsmap=ns);pp=w(p,'pPr')
    w(pp,'pStyle',val='Normal');w(pp,'keepNext',val=0);w(pp,'keepLines',val=1);w(pp,'widowControl',val=0)
    w(pp,'bidi',val=0);w(pp,'snapToGrid',val=0);w(pp,'spacing',before=0,after=0,line=240,lineRule='auto')
    w(pp,'ind',left=0,right=0,firstLine=0);w(pp,'jc',val='center');w(pp,'outlineLvl',val=9)
    rr=w(p,'r');drawing=w(rr,'drawing')
    cx=2377440;cy=cx*497//500
    inline=add(drawing,WP,'inline',{'distT':'0','distB':'0','distL':'0','distR':'0'})
    add(inline,WP,'extent',{'cx':str(cx),'cy':str(cy)})
    add(inline,WP,'effectExtent',{'l':'0','t':'0','r':'0','b':'0'})
    add(inline,WP,'docPr',{'id':'7015015','name':'Kant statue','descr':'تمثال إيمانويل كانط'})
    lock=add(inline,WP,'cNvGraphicFramePr');add(lock,D,'graphicFrameLocks',{'noChangeAspect':'1'})
    gr=add(inline,D,'graphic');gd=add(gr,D,'graphicData',{'uri':PIC[1:-1]})
    pic=add(gd,PIC,'pic');nv=add(pic,PIC,'nvPicPr')
    add(nv,PIC,'cNvPr',{'id':'7015015','name':'Kant statue photograph'});np=add(nv,PIC,'cNvPicPr');add(np,D,'picLocks',{'noChangeAspect':'1'})
    bf=add(pic,PIC,'blipFill');add(bf,D,'blip',{R+'embed':RID});stretch=add(bf,D,'stretch');add(stretch,D,'fillRect')
    sp=add(pic,PIC,'spPr');xf=add(sp,D,'xfrm');add(xf,D,'off',{'x':'0','y':'0'});add(xf,D,'ext',{'cx':str(cx),'cy':str(cy)})
    gg=add(sp,D,'prstGeom',{'prst':'rect'});add(gg,D,'avLst')
    return p
def blank(*,sep=False):
    p=E.Element(W+'p',{A:SPACER} if sep else {})
    pp=w(p,'pPr');w(pp,'keepNext',val=int(sep));w(pp,'keepLines',val=1);w(pp,'bidi',val=0);w(pp,'snapToGrid',val=0)
    w(pp,'spacing',before=0,after=0,line=330 if sep else 20,lineRule='exact')
    w(pp,'ind',left=0,right=0,firstLine=0);w(pp,'jc',val='center')
    return p
def prior_botanical_picture():
    # The supplied frame and photo remain distinct Word picture objects.
    # The frame reserves the full inline height; the photograph floats
    # centered inside this same paragraph, without displacing any text.
    p=photo_para()
    p.attrib.pop(A)
    inline=next(p.iter(WP+'inline'))
    cx=3291840;cy=3657600
    inline.find(WP+'extent').attrib.update({'cx':str(cx),'cy':str(cy)})
    dp=inline.find(WP+'docPr');dp.attrib.update({'id':'7015020','name':'Botanical frame','descr':'زخرفة نباتية'})
    next(p.iter(PIC+'cNvPr')).attrib.update({'id':'7015020','name':'Botanical frame'})
    next(p.iter(D+'blip')).set(R+'embed',FRAME_RID)
    next(p.iter(D+'xfrm')).find(D+'ext').attrib.update({'cx':str(cx),'cy':str(cy)})
    q=photo_para();r=q.find(W+'r');drawing=r.find(W+'drawing');inl=drawing[0]
    anch=E.Element(WP+'anchor',{'distT':'0','distB':'0','distL':'0','distR':'0','simplePos':'0','relativeHeight':'251658240','behindDoc':'0','locked':'0','layoutInCell':'1','allowOverlap':'1'})
    add(anch,WP,'simplePos',{'x':'0','y':'0'})
    h=add(anch,WP,'positionH',{'relativeFrom':'column'});add(h,WP,'align').text='center'
    v=add(anch,WP,'positionV',{'relativeFrom':'paragraph'});add(v,WP,'posOffset').text=str((cy-2377440*497//500)//2)
    for child in list(inl):
        if child.tag==WP+'docPr':add(anch,WP,'wrapNone')
        anch.append(child)
    drawing.replace(inl,anch)
    p.append(r);p.set(A,PID)
    return p
def vector_botanical_picture():
    # Keep both supplied images intact. Native Word transparency lets
    # the portrait fill the complete opening rather than sit on a mat.
    p=photo_para();inline=next(p.iter(WP+'inline'))
    cx=3291840;cy=cx*497//500
    inline.find(WP+'extent').attrib.update({'cx':str(cx),'cy':str(cy)})
    next(p.iter(D+'xfrm')).find(D+'ext').attrib.update({'cx':str(cx),'cy':str(cy)})
    q=prior_botanical_picture();r=q.find(W+'r');drawing=r.find(W+'drawing');inl=drawing[0]
    # Slight overhang keeps the frame ornament visible around the photo.
    fx=cx;fy=cy
    inl.find(WP+'extent').attrib.update({'cx':str(fx),'cy':str(fy)})
    next(r.iter(D+'xfrm')).find(D+'ext').attrib.update({'cx':str(fx),'cy':str(fy)})
    blip=next(r.iter(D+'blip'));blip.set(R+'embed',VECTOR_RID)
    anch=E.Element(WP+'anchor',{'distT':'0','distB':'0','distL':'0','distR':'0','simplePos':'0','relativeHeight':'251658240','behindDoc':'0','locked':'0','layoutInCell':'1','allowOverlap':'1'})
    add(anch,WP,'simplePos',{'x':'0','y':'0'})
    h=add(anch,WP,'positionH',{'relativeFrom':'column'});add(h,WP,'align').text='center'
    v=add(anch,WP,'positionV',{'relativeFrom':'paragraph'});add(v,WP,'posOffset').text='0'
    for child in list(inl):
        if child.tag==WP+'docPr':add(anch,WP,'wrapNone')
        anch.append(child)
    drawing.replace(inl,anch);p.append(r)
    p.find(W+'pPr/'+W+'keepNext').set(W+'val','1')
    return p
def botanical_picture():
    p=prior_botanical_picture()
    runs=p.findall(W+'r')
    frame=runs[0];photo=runs[1]
    # Exact supplied classical frame, enlarged portrait in the full inner opening.
    fw=3291840;fh=3337560;pw=2926080;ph=pw*497//500
    inline=next(frame.iter(WP+'inline'))
    inline.find(WP+'extent').attrib.update({'cx':str(fw),'cy':str(fh)})
    next(frame.iter(D+'xfrm')).find(D+'ext').attrib.update({'cx':str(fw),'cy':str(fh)})
    anchor=next(photo.iter(WP+'anchor'))
    anchor.find(WP+'extent').attrib.update({'cx':str(pw),'cy':str(ph)})
    next(photo.iter(D+'xfrm')).find(D+'ext').attrib.update({'cx':str(pw),'cy':str(ph)})
    anchor.find(WP+'positionV/'+WP+'posOffset').text=str((fh-ph)//2)
    p.find(W+'pPr/'+W+'keepNext').set(W+'val','1')
    return p
def caption(pid, txt, size, bold=False, before=0):
    p=E.Element(W+'p',{A:pid});pp=w(p,'pPr');w(pp,'pStyle',val='Normal');w(pp,'keepNext',val=int(bold));w(pp,'keepLines',val=1);w(pp,'bidi',val=1);w(pp,'snapToGrid',val=0)
    w(pp,'spacing',before=before,after=0,line=300 if bold else 255,lineRule='exact')
    w(pp,'ind',left=0,right=0,firstLine=0);w(pp,'jc',val='center')
    r=w(p,'r');rp=w(r,'rPr');w(rp,'rFonts',ascii='Arial',hAnsi='Arial',cs='Arial',eastAsia='Arial');w(rp,'b',val=int(bold));w(rp,'bCs',val=int(bold));w(rp,'color',val='000000');w(rp,'sz',val=size);w(rp,'szCs',val=size);w(rp,'rtl',val=1)
    w(r,'t').text=txt
    return p
def corner_frame(*,prior=False,vector=False):
    t=E.Element(W+'tbl');pr=w(t,'tblPr');w(pr,'tblW',type='dxa',w=5500);w(pr,'jc',val='center')
    borders=w(pr,'tblBorders')
    for side in ('top','left','bottom','right','insideH','insideV'):w(borders,side,val='nil')
    w(pr,'tblLayout',type='fixed');m=w(pr,'tblCellMar')
    for side in ('top','left','bottom','right'):w(m,side,type='dxa',w=0)
    w(pr,'tblCaption',val='KantPhotoBotanicalFrame')
    grid=w(t,'tblGrid');w(grid,'gridCol',w=5500)
    row=w(t,'tr');rp=w(row,'trPr');w(rp,'cantSplit')
    cell=w(row,'tc');cp=w(cell,'tcPr');w(cp,'tcW',w=5500,type='dxa');w(cp,'vAlign',val='center')
    p=prior_botanical_picture() if prior else vector_botanical_picture() if vector else botanical_picture();cell.append(p)
    if not prior:
        cell.append(caption('700B5018','تمثال إيمانويل كانط',26,True,100))
        cell.append(caption('700B5019','تصميم كريستيان دانييل راوخ (١٨٥٧)',22))
        cell.append(caption('700B501A','النصب القائم: جامعة كانط، كالينينغراد، روسيا (١٩٩٢)',20))
    return t,p
def frame_and_spacer(p):
    t=next(x for x in p.iterancestors(W+'tbl'))
    sep=t.getprevious();assert sep is not None and sep.get(A)==SPACER
    assert any(normalized(t)==normalized(corner_frame(prior=q,vector=v)[0]) for q,v in ((True,False),(False,True),(False,False))),'botanical frame differs'
    assert normalized(sep)==normalized(blank(sep=True)),'photo spacer differs'
    assert t.getnext() is not None and t.getnext().get(A)=='700B5014'
    return t,sep
def locate(root):
    ps=[p for p in root.iter(W+'p') if p.get(A)==PID]
    assert len(ps)<=1
    return ps[0] if ps else None
def verify(root,z):
    p=locate(root);photo=p is not None and p.find(W+'r/'+W+'drawing') is not None
    rel=E.fromstring(z.read(RELS));rr=[x for x in rel if x.get('Id')==RID]
    fr=[x for x in rel if x.get('Id') in (FRAME_RID,VECTOR_RID)]
    assert bool(rr)==photo and (MEDIA in z.namelist())==photo
    assert bool(fr)==photo and ((FRAME_MEDIA in z.namelist()) or (VECTOR_MEDIA in z.namelist()))==photo
    if not photo:
        assert not any(q.get(A)==SPACER for q in root.iter(W+'p'))
        return 0
    assert len(rr)==1 and rr[0].get('Target')==TARGET and rr[0].get('Type')==R[1:-1]+'/image'
    assert z.read(MEDIA)==bytes_photo()
    assert len(fr)==1 and fr[0].get('Type')==R[1:-1]+'/image'
    if fr[0].get('Id')==FRAME_RID:
        assert fr[0].get('Target')==FRAME_TARGET and z.read(FRAME_MEDIA)==bytes_frame()
    else:
        assert fr[0].get('Target')==VECTOR_TARGET and z.read(VECTOR_MEDIA)==bytes_vector()
    assert any(normalized(p)==normalized(q()) for q in (botanical_picture,prior_botanical_picture,vector_botanical_picture)),'unexpected picture layout'
    assert len([x for x in root.iter(WP+'docPr') if x.get('id')=='7015015'])==1
    # Confirm the quote frame, separation and original compact title geometry
    # without mistaking the user-approved image for the superseded character art.
    t,sep=frame_and_spacer(p);b=t.getparent();old=braille();b.remove(sep);b.replace(t,old)
    assert verify_braille(root)==1
    b.replace(old,t);t.addprevious(sep)
    return 1
def convert(src,*,reverse=False):
    with ZipFile(src) as z:
        root=E.fromstring(z.read(DOC),E.XMLParser(huge_tree=True))
        present=verify(root,z)
        if present!=reverse:return None
        p=locate(root)
        if reverse:
            assert present and p is not None
            t,sep=frame_and_spacer(p);body=t.getparent();body.remove(sep);body.replace(t,braille())
        else:
            assert verify_braille(root)==1 and p is not None
            ct=E.fromstring(z.read('[Content_Types].xml'))
            assert any(x.tag==CT+'Default' and x.get('Extension')=='jpg' and x.get('ContentType')=='image/jpeg' for x in ct)
            body=p.getparent();t,_=corner_frame();body.replace(p,t);t.addprevious(blank(sep=True))
        rel=E.fromstring(z.read(RELS))
        if reverse:
            rel.remove(next(x for x in rel if x.get('Id')==RID))
            rel.remove(next(x for x in rel if x.get('Id') in (FRAME_RID,VECTOR_RID)))
        else:
            add(rel,REL,'Relationship',{'Id':RID,'Type':R[1:-1]+'/image','Target':TARGET})
            add(rel,REL,'Relationship',{'Id':FRAME_RID,'Type':R[1:-1]+'/image','Target':FRAME_TARGET})
        mods={DOC:E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True),
              RELS:E.tostring(rel,encoding='UTF-8',xml_declaration=True,standalone=True)}
        out=BytesIO()
        with ZipFile(out,'w') as zz:
            zz.comment=z.comment
            for item in z.infolist():
                if reverse and item.filename in (MEDIA,FRAME_MEDIA,VECTOR_MEDIA):continue
                zz.writestr(copy(item),mods[item.filename] if item.filename in mods else z.read(item))
            if not reverse:
                zz.writestr(MEDIA,bytes_photo());zz.writestr(FRAME_MEDIA,bytes_frame())
        out.seek(0)
        return out
def apply_file(path,*,reverse=False):
    result=convert(path,reverse=reverse)
    if result is None:return 0
    p=Path(path);tmp=p.with_suffix('.kant-photo.tmp');tmp.write_bytes(result.getvalue())
    with ZipFile(tmp) as z:
        assert z.testzip() is None
        root=E.fromstring(z.read(DOC),E.XMLParser(huge_tree=True))
        assert verify(root,z)==int(not reverse)
    tmp.replace(p)
    return 1
