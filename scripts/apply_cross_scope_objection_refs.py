#!/usr/bin/env python3
"""Collapse verified cross-scope duplicate objection replies to traceable references."""
from pathlib import Path
from zipfile import ZipFile
from copy import copy, deepcopy
from xml.etree import ElementTree as ET
from xml.sax.saxutils import escape, unescape
import difflib, hashlib, json, re, unicodedata

from apply_verified_edits import source_paragraphs, apply_edits
from apply_explanatory_sections import DOC, W, W14, pars, plain, splice
from polish_preliminary_prose import equivalent

ROOT=Path(__file__).resolve().parents[1]
SOURCE=ROOT/'source/r2.docx'
REVIEWED=ROOT/'edits/r2-reviewed.docx'
LEDGER=ROOT/'edits/approved.json'
REPORT=ROOT/'review/cross-scope-objection-audit-verification.json'
DIGEST='326899c9f7ae7e29626873a8daceaca2f9f4600cb5141f373e23a992204ffd02'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
MARK='سبق هذا الاعتراض بعينه في'
DIFF_MARK='يشترك هذا الاعتراض مع'
MANUAL={
 '45841E51':('754054DF','الوصل / المُبرهنة 4',
   'يشترك هذا الاعتراض مع اعتراض الوصل 4 في رد كفاية الفعل الذهني بمجرده لتأسيس الصدق، ويفترق عنه هنا في أن محل الفحص هو قصر الصدق على فعل الذهن في سياق الوصل 10، أما هناك فمحل الفحص كفاية مجرد وقوع الحكم معيارا لصدقه؛ لذلك يحفظ هذا الموضع جوابه المحلي ولا يختصر إلى الإحالة.'),
 '2FE4842D':('10F4D0DE','الوصل / المُبرهنة 33',
   'يشترك هذا الاعتراض مع اعتراض الوصل 33 في عنوان نقص الحصر، ويفترق عنه هنا في المقسوم: حصر الوصل 33 يدور على المفهوم والعين وجهة الصدق والحد الموردي والنوعي والوجه غير الماهوي والنمط واللفظ، أما الحصر هنا فيدور على أنحاء الزمان من الرتبة السيلانية والمقدار والقالب والظهور والنسبة والمفهوم واللفظ؛ لذلك لا يقوم جواب الوصل 33 مقام فحص استيعاب هذا الحصر.')
}
PAIR_DETAIL={
 ('القضية 7','القضية 7.5'):'ويختص الموضع الحالي بامتداد الحكم إلى القضية 7.5، بينما الرد المحال إليه متعلق بعين الوجه الاعتراضي المشترك.',
 ('القضية 24','الوصل / المُبرهنة -2'):'ويتبدل هنا موضوع التطبيق إلى شرط الإمكان الترنسندنتالي، فيبقى خصوص هذا التنزيل مستندا إلى فروض الوصل الحالي.',
 ('الوصل / المُبرهنة 4','الوصل / المُبرهنة 10'):'ويتبدل هنا موضع التنزيل إلى الوصل 10، بينما الرد المحال إليه متعلق بجهاز الثبوت الرتبي والحكم المشترك بين الموضعين.',
 ('الوصل / المُبرهنة 23','الوصل / المُبرهنة 24'):'ويتعلق خصوص الوصل 24 بإثبات ماهية المادة النوعية بقدر حدها واستعدادها، وهو أثر محلي لا يستخرج من مجرد الإحالة إلى الوصل 23.'
}

def norm(s):
    s=''.join(c for c in unicodedata.normalize('NFKD',s) if not unicodedata.combining(c))
    s=re.sub('[أإآ]','ا',s).replace('ة','ه').replace('ى','ي')
    s=re.sub(r'[^\w\s]',' ',s)
    return re.sub(r'\s+',' ',s).strip()

def vals(xml,p):
    return [unescape(xml[a:b].decode('utf-8')) for a,b in p.runs]

def ptext(xml,p):
    return ''.join(vals(xml,p))

def short_scope(s):
    return s.replace('الوصل / المُبرهنة','الوصل').replace('الوصل / المبرهنة','الوصل')

def observations(current):
    root=ET.fromstring(current)
    ps=[p for p in root.iter(W+'p') if p.get(W14+'paraId')]
    out=[];scope=''
    for i,p in enumerate(ps):
        t=plain(p).strip()
        st=p.find(W+'pPr/'+W+'pStyle');style=st.get(W+'val') if st is not None else ''
        if style in ('Heading1','Heading2','Heading3') and t and not t.startswith('اعتراض'):
            if ('الوصل' in t or 'القضية' in t or 'المبرهنة' in t or t.startswith('قبلي')):
                scope=t
        if not t.startswith('اعتراض'):continue
        before=t.split('الجواب',1)[0].strip()
        title=re.sub(r'^اعتراض\s+[^:：.]{0,8}[:：.]?\s*','',before)
        if 'الجواب' in t:
            answer=t.split('الجواب',1)[1].strip(' :؛.')
            answer_pid=p.get(W14+'paraId')
            inline=True
        elif i+1<len(ps) and plain(ps[i+1]).strip().startswith('الجواب'):
            answer=plain(ps[i+1]).strip()
            answer_pid=ps[i+1].get(W14+'paraId')
            inline=False
        else:
            answer='';answer_pid=None;inline=False
        out.append({'i':i,'pid':p.get(W14+'paraId'),'scope':scope,'title':title,'nt':norm(title),
                    'answer':answer,'answer_pid':answer_pid,'inline':inline,'whole':t})
    return out

def reference_base(scope,pid):
    v=int(hashlib.sha256(pid.encode('utf-8')).hexdigest()[:8],16)%4
    scope=short_scope(scope)
    return [
      f"سبق هذا الاعتراض بعينه في {scope} ويجري هنا اصل الجواب السابق من جهة المادة المشتركة؛ لان الاعتراضين متحدان في جهة الدفع الحاكمة. ",
      f"سبق هذا الاعتراض بعينه في {scope} ويحفظ هذا الموضع حكم الجواب هناك بقدر الوجه المشترك؛ لاتحاد مادة الاعتراض ومسار دفعها. ",
      f"سبق هذا الاعتراض بعينه في {scope} وتكفي الاحالة اليه في اصل الرد المشترك؛ لان جهة الاعتراض والانتقال الرافع لها واحدة. ",
      f"سبق هذا الاعتراض بعينه في {scope} ويستصحب هنا جوابه في القدر المشترك؛ لتطابق مادة الاعتراض والجهة التي ينحل بها. ",
    ][v]

def restyle_plan(obs):
    legacy=re.compile(
      r"سبق هذا الاعتراض بعينه في (?P<scope>.+?) والجواب هناك جار هنا من الجهة نفسها؛ "
      r"لان مادة الاعتراض والانتقال الذي يدفعها متطابقان\. "
    )
    plans=[]
    for cur in obs:
        if not cur.get('answer_pid') or MARK not in cur.get('answer',''):
            continue
        answer=cur['answer'].replace('لأن','لان')
        m=legacy.search(answer)
        if not m:
            continue
        old=m.group(0)
        new_base=reference_base(m.group('scope'),cur['answer_pid'])
        if cur['inline']:
            new=cur['whole'].replace(old,new_base,1).replace('لأن مادة الاعتراض والانتقال الذي يدفعها متطابقان. ','',1)
        else:
            new=cur['whole'].replace(old,new_base,1).replace('لأن مادة الاعتراض والانتقال الذي يدفعها متطابقان. ','',1)
        if new==cur['whole']:
            # Preserve original hamza spelling while replacing the exact legacy prefix.
            old_h=old.replace('لان','لأن')
            new=cur['whole'].replace(old_h,new_base,1)
        if new!=cur['whole']:
            plans.append({
              'pid':cur['answer_pid'],'objection_pid':cur['pid'],'previous_pid':None,
              'previous_answer_pid':None,'previous_scope':m.group('scope'),
              'current_scope':cur['scope'],'title':cur['title'],'similarity':None,
              'new_text':new,'kind':'restyled_duplicate_reference'
            })
    return plans

def exact_plan(obs):
    by={}
    plans=[]
    for cur in obs:
        if len(cur['nt'])<=10 or not cur['answer_pid'] or not cur['answer']:continue
        prior=[x for x in by.get(cur['nt'],[]) if x['scope']!=cur['scope'] and x['answer']]
        if MARK not in cur['answer'] and prior:
            prev=max(prior,key=lambda x:difflib.SequenceMatcher(None,norm(x['answer']),norm(cur['answer'])).ratio())
            sim=difflib.SequenceMatcher(None,norm(prev['answer']),norm(cur['answer'])).ratio()
            if sim>=0.985:
                base=reference_base(prev['scope'],cur['answer_pid'])
                detail=PAIR_DETAIL.get((prev['scope'],cur['scope']),
                       f"وخصوص النتيجة في {short_scope(cur['scope'])} يبقى مستندا إلى برهانها المحلي ولا يستخرج من مجرد الإحالة.")
                ref=base+detail
                if cur['inline']:
                    prefix=cur['whole'].split('الجواب',1)[0]
                    new=prefix+'الجواب: '+ref
                else:
                    new='الجواب: '+ref
                plans.append({'pid':cur['answer_pid'],'objection_pid':cur['pid'],'previous_pid':prev['pid'],
                              'previous_answer_pid':prev['answer_pid'],'previous_scope':prev['scope'],
                              'current_scope':cur['scope'],'title':cur['title'],'similarity':sim,'new_text':new,
                              'kind':'exact_duplicate'})
        by.setdefault(cur['nt'],[]).append(cur)
    return plans

def patch(path=REVIEWED):
    path=Path(path)
    assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()==DIGEST
    ledger=json.loads(LEDGER.read_text(encoding='utf-8'))
    with ZipFile(SOURCE) as z:source=z.read(DOC)
    with ZipFile(path) as z:current=z.read(DOC)
    obs=observations(current)
    existing_exact=sum(MARK in o['answer'] for o in obs if o.get('answer'))
    existing_diff=sum(DIFF_MARK in plain(p) for p in ET.fromstring(current).iter(W+'p'))
    plans=exact_plan(obs)+restyle_plan(obs)
    if not plans and existing_exact>=50 and existing_diff>=2:
        REPORT.write_text(json.dumps({'exact_duplicate_references':existing_exact,'different_angle_notes':existing_diff,'changed':0,'records':[]},ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
        print('Cross-scope objection audit already present:',existing_exact,'exact references;',existing_diff,'different-angle notes.')
        return
    assert len(plans)>=50,('cross-scope exact duplicates unexpectedly low',len(plans),existing_exact)
    current_by={o['pid']:o for o in obs}
    for pid,(prev_answer,prev_scope,note) in MANUAL.items():
        node=next((p for p in ET.fromstring(current).iter(W+'p') if p.get(W14+'paraId')==pid),None)
        assert node is not None,pid
        cur=plain(node).strip()
        if DIFF_MARK not in cur:
            plans.append({'pid':pid,'objection_pid':pid if cur.startswith('اعتراض') else None,
                          'previous_pid':None,'previous_answer_pid':prev_answer,'previous_scope':prev_scope,
                          'current_scope':current_by.get(pid,{}).get('scope',''),'title':'','similarity':None,
                          'new_text':cur+' '+note,'kind':'different_angle'})
    uniq={p['pid']:p for p in plans};plans=list(uniq.values())
    ids=set(uniq)
    sp=source_paragraphs(source,ids);cp=source_paragraphs(current,ids)
    assert sp.keys()==ids and cp.keys()==ids
    ledger_view=apply_edits(source,ledger);lp=source_paragraphs(ledger_view,ids)
    root,prior=pars(current);changes=[];changed=[];audit=[]
    led={e['para_id']:deepcopy(e) for e in ledger}
    for p in plans:
        pid=p['pid'];target=p['new_text'];cur=ptext(current,cp[pid]);expected=ptext(ledger_view,lp[pid])
        if cur!=target:
            assert equivalent(cur,expected),(pid,'current Word differs from approved ledger')
            cv=vals(current,cp[pid]);nz=[i for i,x in enumerate(cv) if x];assert nz,pid;first=nz[0]
            for i,(a,b) in enumerate(cp[pid].runs):
                new=escape(target if i==first else '').encode('utf-8')
                if current[a:b]!=new:changes.append((a,b,new))
            changed.append(pid)
        sv=vals(source,sp[pid]);sn=[i for i,x in enumerate(sv) if x];assert sn,pid;first=sn[0]
        runs=[{'run':i+1,'old':x,'new':target if i==first else ''} for i,x in enumerate(sv)
              if x and x!=(target if i==first else '')]
        e=led.get(pid,{})
        evid=list(dict.fromkeys([*(e.get('evidence') or []),
             f"document:{sp[pid].ordinal:05d}",
             'review/cross-scope-objection-audit.md']))
        if p.get('previous_answer_pid'):
            pp=source_paragraphs(source,{p['previous_answer_pid']})[p['previous_answer_pid']]
            evid.append(f"document:{pp.ordinal:05d}")
        e.update({'locator':f"document:{sp[pid].ordinal:05d}",'para_id':pid,'status':'approved',
                  'kind':'cross_scope_objection_reference','runs':runs,'evidence':list(dict.fromkeys(evid)),
                  'inference_effect':'اختصار تكرار عابر للقضايا مع حفظ خصوص جهة الموضع الحالي',
                  'dependent_review':'review/cross-scope-objection-audit.md',
                  'formatting_policy':'regular-proof-prose-v1'})
        led[pid]=e
        audit.append({k:v for k,v in p.items() if k!='new_text'}|{'locator':f"document:{sp[pid].ordinal:05d}",'new_text':target})
    new=splice(current,changes);rr,ps=pars(new)
    assert list(prior)==list(ps)
    assert all(plain(ps[p['pid']])==p['new_text'] for p in plans)
    unchanged=set(prior)-set(changed)
    assert all(ET.tostring(prior[k])==ET.tostring(ps[k]) for k in unchanged)
    for tag in (M+'oMath',W+'bookmarkStart',W+'bookmarkEnd',W+'sectPr',W+'fldChar',W+'instrText'):
        assert [ET.tostring(x) for x in root.iter(tag)]==[ET.tostring(x) for x in rr.iter(tag)],tag
    out=[];seen=set()
    for e in ledger:
        pid=e['para_id'];out.append(led[pid]);seen.add(pid)
    for pid in ids-seen:out.append(led[pid])
    if changes:
        tmp=path.with_suffix('.cross-objections.tmp')
        with ZipFile(path) as zin,ZipFile(tmp,'w') as zout:
            zout.comment=zin.comment
            for item in zin.infolist():zout.writestr(copy(item),new if item.filename==DOC else zin.read(item.filename))
        with ZipFile(path) as a,ZipFile(tmp) as b:
            assert b.testzip() is None and a.namelist()==b.namelist()
            assert all(a.read(k)==b.read(k) for k in a.namelist() if k!=DOC)
        tmp.replace(path)
    LEDGER.write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    report={'exact_duplicate_references':sum(p['kind'] in ('exact_duplicate','restyled_duplicate_reference') for p in plans),
            'different_angle_notes':sum(p['kind']=='different_angle' for p in plans),
            'changed':len(changed),'records':audit}
    REPORT.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print('Verified cross-scope objection audit:',report['exact_duplicate_references'],'exact references;',
          report['different_angle_notes'],'different-angle notes;',len(changed),'Word paragraphs changed.')
    print('Preserved unrelated paragraphs, math, fields, bookmarks, sections and package parts.')

if __name__=='__main__':
    patch()
