#!/usr/bin/env python3
"""Record chapter 2.5 and dialectical-obligation closure only after all gates passed."""
from pathlib import Path
import json,re

ROOT=Path(__file__).resolve().parents[1]

def insert_after_heading(text,heading,paragraph):
    if paragraph in text:return text
    assert heading in text,heading
    return text.replace(heading,heading+'\n\n'+paragraph,1)

def main():
    c25=json.loads((ROOT/'review/chapter25-final-gate-verification.json').read_text(encoding='utf-8'))
    ob=json.loads((ROOT/'review/obligations-final-closure-verification.json').read_text(encoding='utf-8'))
    assert c25['status']=='verified'
    assert c25['objections']==307 and c25['formal_objection_coverage']==307
    assert c25['removed_wrong_context_paragraphs']==304
    assert c25['core_and_opening_exact']>=90
    assert c25['borderless_parallel_tables']>0
    assert ob['records']==12 and ob['insertions']==1
    verification=(ROOT/'formal/verification.txt').read_text(encoding='utf-8')
    m=re.findall(r'(\d+) Lean source declarations audited with no axiom dependencies',verification)
    assert m,'Lean audit count missing'
    proofs=int(m[-1])

    c25state=(f"أُغلق باب ٢ ونصف على صيغ الجسر المصححة بعد حذف 304 فقرة منسوخة خطأ من مادة التناقض الرابع داخل التناقض الخامس وفحص {c25['objections']} اعتراضا باقيا في مواضعه الصحيحة "
              f"وربطها جميعا بالنطاق الصوري، وحذف {c25['removed_wrong_context_paragraphs']} فقرة منقولة خطأ من برهان الواحد والكثير داخل التناقض الخامس، "
              f"وتحقق {c25['borderless_parallel_tables']} جدولا متوازيا بلا حدود ظاهرة. "
              "سُحبت صيغ التناقض المطلقة التي كانت توحد جهات أو رتبًا متغايرة، وصارت النتائج شرطية على جسرها المصرح. "
              "[التقرير](chapter25-full-closure.md)")
    obstate=("أُغلق الملحق الجدلي في الإلزامات الثلاثة عشر على جهة الإلزام الداخلي: "
             "صُححت الخواتيم المطلقة إلى ما يلزم من فروض كل إلزام، وفُحصت 312 اعتراضا؛ "
             "309 بأجوبة نثرية صريحة و3 اعتراضات ذات OMML يحكمها تصحيح الجسر المنتج في الإلزام 11. "
             "[التقرير](obligations-final-closure.md)")
    leanstate=f"نجح الفحص الكامل على {proofs} تصريحا مصدرِيا بلا اعتماد على مسلمات صورية."

    p=ROOT/'review/CONTINUATION.md';s=p.read_text(encoding='utf-8')
    h='## الحالة الحالية المعتمدة'
    s=insert_after_heading(s,h,c25state+'\n\n'+obstate+'\n\n'+leanstate)
    p.write_text(s,encoding='utf-8')

    p=ROOT/'review/accepted-edits.md';s=p.read_text(encoding='utf-8')
    if '## إغلاق باب ٢ ونصف والملحق الجدلي' not in s:
        s+=('\n## إغلاق باب ٢ ونصف والملحق الجدلي\n\n'+c25state+'\n\n'+obstate+'\n\n'+leanstate+'\n')
        p.write_text(s,encoding='utf-8')

    p=ROOT/'review/open-issues.md';s=p.read_text(encoding='utf-8')
    pat=r"## باب الإلزامات الثلاثة عشر — الملازمات غير المستوفاة فقط\n.*?(?=\n\nإعادة بناء مشتركة لقبلي ٢ و٣:)"
    repl=("## باب الإلزامات الثلاثة عشر — مغلق في المطالب المحررة\n\n"
          +obstate+"\n\n"
          "أُزيلت من قائمة العمل المطالب الأوسع التي لم تكن تلزم من مقدمات الإلزام، "
          "إما بتقييد النتيجة بحزمة فروضها أو بإظهار الجسر المستقل اللازم. "
          "هذا الحكم لا يحول الفروض الجدلية إلى حقائق خارجية ولا يثبت دعاوى أوسع من الخواتيم المعتمدة.")
    ns,n=re.subn(pat,repl,s,flags=re.S)
    assert n in (0,1),n
    if n==0:
        assert '## باب الإلزامات الثلاثة عشر — مغلق في المطالب المحررة' in s
        ns=s
    p.write_text(ns,encoding='utf-8')

    p=ROOT/'review/REVISION-PLAN.md';s=p.read_text(encoding='utf-8')
    heading='## إغلاق المرحلتين ٧ و٨'
    if heading not in s:
        s+=('\n'+heading+'\n\n'+c25state+'\n\n'+obstate+'\n\n'+leanstate+'\n')
        p.write_text(s,encoding='utf-8')

    print('Recorded chapter 2.5 and obligations closure after all gates:',proofs,'Lean declarations.')

if __name__=='__main__':
    main()
