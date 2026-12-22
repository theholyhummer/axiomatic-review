"""Install the two native Prior Zero charts; validate against the original tables."""
import sys
from copy import copy, deepcopy
from pathlib import Path
from re import fullmatch
from zipfile import ZipFile, ZIP_DEFLATED
from lxml import etree as E
from refine_qabli_circular_displays import refined_asset

W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
P='{http://schemas.openxmlformats.org/drawingml/2006/wordprocessingDrawing}'
C='{http://schemas.openxmlformats.org/drawingml/2006/chart}'
M='{http://schemas.openxmlformats.org/markup-compatibility/2006}'
R='{http://schemas.openxmlformats.org/officeDocument/2006/relationships}'
PR='{http://schemas.openxmlformats.org/package/2006/relationships}'
CT='{http://schemas.openxmlformats.org/package/2006/content-types}'
SCOPE={'76E10038':('76E10037','76E10065',2),'76E1006F':('76E1006E','76E10083',1)}
DOC='word/document.xml'
RELS='word/_rels/document.xml.rels'
TYPES='[Content_Types].xml'
def dump(x):
    return E.tostring(x,xml_declaration=True,encoding='UTF-8',standalone=True)
def header(el):
    return next((p.get(A) for p in el.iter(W+'p') if p.get(A)),None)
def table_values(el):
    return [[ ''.join(t.text or '' for t in cell.iter(W+'t')).strip()
              for cell in row.findall(W+'tc')] for row in el.findall(W+'tr')]
def tables(body):
    found={}
    for node in body.findall(W+'tbl'):
        dp=next(node.iter(P+'docPr'),None)
        m=fullmatch(r'رسم الجدول ([12])(?: إصدار [٠-٩]+)?',dp.get('name','')) if dp is not None else None
        if m:
            i=int(m[1])
            assert i not in found and len(list(node.iter(C+'chart')))==1
            found[i]=node
    return found

def chart_parts(i):
    return (f'word/charts/qabli-zero-{i}.xml',f'word/charts/_rels/qabli-zero-{i}.xml.rels',f'word/embeddings/qabli-zero-{i}.xlsx')

def restore_source_tables_for_replay(root, package, asset):
    """Reverse just the two publication-only displays before strict Fitch reconstruction."""
    body = root.find(W+'body')
    installed = tables(body)
    if not installed:
        return {}, set()
    assert set(installed) == {1, 2}
    rels, types = (E.fromstring(package.read(n)) for n in (RELS, TYPES))
    drop = set()
    def semantic(el):
        return (el.tag, tuple(sorted(el.attrib.items())), el.text, tuple(semantic(c) for c in el))
    versions={next(node.iter(P+'docPr')).get('name') for node in installed.values()}
    old_names={f'رسم الجدول {i} إصدار ٢' for i in (1,2)}
    new_names={f'رسم الجدول {i} إصدار ٣' for i in (1,2)}
    v4_names={f'رسم الجدول {i} إصدار ٤' for i in (1,2)}
    assert versions in (old_names,new_names,v4_names), ('unrecognized display version',versions)
    recognized_asset=asset if versions==old_names else refined_asset(asset,version=3 if versions==new_names else 4)
    with ZipFile(recognized_asset) as a:
        for key, (before, after, i) in SCOPE.items():
            current = installed[i]
            assert (current.getprevious().get(A), current.getnext().get(A)) == (before, after), key
            assert not any(header(x) == key for x in body.findall(W+'tbl')), key
            expected = E.fromstring(a.read(f'frame{i}.xml'))
            cp, ep = (next(el.iter(P+'docPr')) for el in (current, expected))
            ec = next(expected.iter(C+'chart'))
            rid = next(current.iter(C+'chart')).get(R+'id')
            ep.set('id', cp.get('id'))
            ec.set(R+'id', rid)
            assert semantic(current) == semantic(expected), (i, 'published display drift')
            [r] = [x for x in rels if x.get('Id') == rid]
            assert r.get('Target') == f'charts/qabli-zero-{i}.xml' and r.get('Type') == R[1:-1]+'/chart'
            assert len([x for x in rels if x.get('Target') == r.get('Target')]) == 1
            rels.remove(r)
            for n in chart_parts(i):
                assert package.read(n) == a.read(n), n
                if not n.endswith('.xml.rels'):
                    [t] = [x for x in types if x.get('PartName') == '/'+n]
                    types.remove(t)
                drop.add(n)
            source = E.fromstring(a.read(f'original{i}.xml'))
            assert header(source) == key
            ids = [p.get(A) for p in source.iter(W+'p') if p.get(A)]
            assert ids and not set(ids) & {p.get(A) for p in body.iter(W+'p')}
            current.addprevious(source)
            body.remove(current)
    return {RELS: dump(rels), TYPES: dump(types)}, drop

def install(src,dst,asset):
    with ZipFile(src) as z, ZipFile(refined_asset(asset)) as a:
        root=E.fromstring(z.read(DOC)); body=root.find(W+'body')
        rels=E.fromstring(z.read(RELS)); types=E.fromstring(z.read(TYPES))
        wrappers=tables(body)
        assert not wrappers or set(wrappers)=={1,2}
        changed_parts={}
        nextid=max(int(n.get('id')) for n in root.iter(P+'docPr'))+1
        nextrel=max(int(x.get('Id')[3:]) for x in rels if fullmatch(r'rId\d+',x.get('Id','')))+1
        extra={}
        for key,(before,after,i) in SCOPE.items():
            frame=E.fromstring(a.read(f'frame{i}.xml'))
            dp=next(frame.iter(P+'docPr'))
            if wrappers:
                old=wrappers[i]
                prior=next(old.iter(P+'docPr'))
                if prior.get('name')==dp.get('name') and all(z.read(n)==a.read(n) for n in chart_parts(i)):
                    dp.set('id',prior.get('id'))
                    next(frame.iter(C+'chart')).set(R+'id',next(old.iter(C+'chart')).get(R+'id'))
                    def semantic(el):
                        return (el.tag,tuple(sorted(el.attrib.items())),el.text,tuple(semantic(c) for c in el))
                    assert semantic(old)==semantic(frame), (i,'same-version frame drift')
                    continue
                assert (old.getprevious().get(A),old.getnext().get(A))==(before,after),key
                dp.set('id',prior.get('id'))
                keep_rid=next(old.iter(C+'chart')).get(R+'id')
                assert any(x.get('Id')==keep_rid and x.get('Target')==f'charts/qabli-zero-{i}.xml' for x in rels)
                next(frame.iter(C+'chart')).set(R+'id',keep_rid)
                old.addprevious(frame);body.remove(old)
                for n in chart_parts(i):
                    if z.read(n)!=a.read(n):changed_parts[n]=a.read(n)
                continue
            [original]=[t for t in body.findall(W+'tbl') if header(t)==key]
            assert (original.getprevious().get(A),original.getnext().get(A))==(before,after),key
            assert table_values(original)==table_values(E.fromstring(a.read(f'original{i}.xml'))),key
            dp.set('id',str(nextid));nextid+=1
            rid=f'rId{nextrel}';nextrel+=1
            next(frame.iter(C+'chart')).set(R+'id',rid)
            E.SubElement(rels,PR+'Relationship',Id=rid,Type=R[1:-1]+'/chart',Target=f'charts/qabli-zero-{i}.xml')
            for n,ctype in ((f'charts/qabli-zero-{i}.xml','application/vnd.openxmlformats-officedocument.drawingml.chart+xml'),
                            (f'embeddings/qabli-zero-{i}.xlsx','application/vnd.openxmlformats-officedocument.spreadsheetml.sheet')):
                E.SubElement(types,CT+'Override',PartName='/word/'+n,ContentType=ctype)
            for n in (f'word/charts/qabli-zero-{i}.xml',f'word/charts/_rels/qabli-zero-{i}.xml.rels',f'word/embeddings/qabli-zero-{i}.xlsx'):
                assert n not in z.namelist()
                extra[n]=a.read(n)
            original.addprevious(frame)
            body.remove(original)
        if wrappers and not changed_parts:
            dst.write_bytes(src.read_bytes())
            return
        replacements={DOC:dump(root),**changed_parts}
        if not wrappers:
            replacements.update({RELS:dump(rels),TYPES:dump(types)})
        with ZipFile(dst,'w',compression=ZIP_DEFLATED,compresslevel=6) as out:
            out.comment=z.comment
            for inf in z.infolist():
                n=inf.filename
                out.writestr(copy(inf), replacements[n] if n in replacements else z.read(n))
            for n,s in extra.items():
                out.writestr(n,s)
    with ZipFile(src) as x,ZipFile(dst) as y:
        assert y.testzip() is None
        for n in x.namelist():
            if n not in replacements:
                assert x.read(n)==y.read(n),n
        # Reverting the two displays must recover every original body node,
        # including the exact proof text and formatting.
        r=E.fromstring(y.read(DOC))
        source_root=E.fromstring(x.read(DOC))
        for i,n in tables(r.find(W+'body')).items():
            key=next(key for key,(_,_,j) in SCOPE.items() if i==j)
            [original]=[wrappers[i]] if wrappers else [t for t in source_root.find(W+'body').findall(W+'tbl') if header(t)==key]
            n.addprevious(deepcopy(original));n.getparent().remove(n)
        assert dump(r)==dump(E.fromstring(x.read(DOC)))
    print('Verified two native Word charts and exact preservation of all surrounding original proof content and formatting.')
if __name__=='__main__':
    src,dst=map(Path,sys.argv[1:3])
    assert src.resolve()!=dst.resolve()
    install(src,dst,Path(__file__).resolve().parents[1]/'assets/qabli-circular-displays.zip')
    from review_author_navigation_final import patch as apply_author_navigation_final
    apply_author_navigation_final(dst)
