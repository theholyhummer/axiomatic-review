#!/usr/bin/env python3
"""Remove recurrent AI-like discourse framing from the assembled Word manuscript.

The pass is text-only. It preserves paragraph elements, math, bookmarks, fields,
sections, footnote references, and every package part outside word/document.xml.
"""
from __future__ import annotations
import argparse,json,re
from copy import copy
from dataclasses import dataclass,field
from pathlib import Path
from xml.parsers import expat
from xml.etree import ElementTree as ET
from xml.sax.saxutils import escape,unescape
from zipfile import ZipFile

DOC='word/document.xml'
WORD='http://schemas.openxmlformats.org/wordprocessingml/2006/main '
PARA_ID='http://schemas.microsoft.com/office/word/2010/wordml paraId'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'

@dataclass
class P:
    key:str
    para_id:str|None
    ordinal:int
    start:int
    stop:int=0
    runs:list[tuple[int,int]]=field(default_factory=list)

FULL={
'76E00003':"يبحث التأسيس في أصل حق القبول داخل شبكة التسويغ وفي الفرق بين هذا الأصل وبين ترتيب أسطر برهان معين. ويختبر الإغلاق تمام المواد التي يستعملها النسق في الإلزام. صلاحية نقلة معينة وحفظ مدلولها حكم على الانتقال نفسه، أما منشأ استحقاق جميع المواد الداخلة في شبكة الإلزام فحكم أوسع. وتختص الأسس والمبادئ بشروط الحكم وآثارها في القضايا اللاحقة.",
'76E10002':"قد يكون المنطق نفسه محل النزاع قبل استعماله في سائر المباحث. وتفصل صناعة القياس بين صحة صورة الانتقال وصدق مادته وكون العلم الحاصل به برهانيا. ويزيد تعدد الأنظمة المنطقية جهة أخرى: قد يرجع الخلاف إلى مدلول النفي أو معنى الصدق أو مجال الاستدلال، وقد يرجع إلى القاعدة نفسها مع الاتفاق في المدلول. وبتمييز هذه الجهات يتعين هل التعارض بين قضيتين بعينهما أو بين حكمين اختلف موضوعهما أو نوع النفي فيهما. ويفحص قبلي حجية المنطق القياس الحملي وشروط الانتقال بين صوره والخلاف في الفصل والخلف والنفي، والخلف فيه استرداد الحكم من إبطال نقيضه مع تمييزه من إثبات السلب برد فرض الثبوت.",
'76E10003':"اختلاف نظامين في لزوم نتيجة لا يعين منشأ الخلاف وحده؛ فقد يوسع أحدهما مجال الحكم، أو يأخذ الإثبات والنفي بمدلول مغاير، أو يشترط بقاء مادة لا يشترطها الآخر. محل الفحص هو القدر الذي تثبته مادة الانتقال والجهة التي يصح نقل الحكم منها. ويستوفي الجدول البرهاني صور الاختلاف ويردها إلى مواد محددة قابلة للفحص، فلا تستمد الصورة صحتها من مجرد ورودها في صناعة من الصناعات. واستعمال رمز القاعدة تابع لما ثبت من عملها، وبخاصة في استرداد الموجب من الخلف وترتيب النقلات البرهانية.",
'76E00062':"يتعلق اعتراض من يجعل التكذيب أو تغير المعيار أصلا في النظر إلى كل دعوى بالنتيجة والمادة، بينما يتعلق الإغلاق اللزومي بما تستعمله النقلة في حفظ حكمها (راجع قبلي ٦). ويقع الاعتراض إما على المقدمة الداخلة في البرهان أو على اللزوم المدعى أو على انطباق النتيجة على الموضوع. والإغلاق التأسيسي أوسع من حفظ اللزوم لاتصاله بمنشأ الاستحقاق في تمام شبكة الاستعمال.",
'76E3006C':"رد صحة البرهان إلى مبدأ التناقض يتعلق بجهة الرد القاطع وبطريقة تحقيق اللزوم، وتعين ما يلزم عن الفرض في كل قضية يثبت في موضعه. ويفحص الاعتراض ز في ملحق اعتراضات قبلي ٤ أثر ضم الشروط الصورية إلى مادة الدليل ووجه تعين المادة واستحقاقها. ويتلو هذا البحث فحص أصل استحقاق المواد في قبلي ٥.",
'76E00082':"حفظ عين القضية بين المقدمة والنتيجة متعلق بتعين المحمول والموضوع في جهة الحكم. ويظهر أثر ذلك عند الاعتراض على ثبات المعنى لأن محل الفحص هو الجهة التي حفظت فيها الدعوى أثناء الاستدلال. وتبحث القضية التالية مبدأ فعل الحكم ونحو حضور القضية المتناولة بالصدق.",
'76E70023':"تبحث القضية ١١ منشأ الانطباق عند صدق الحمل على خارج عيني، وتبحث القضية ١٢ استقلال معيار الصدق عن تمام الوعي الكلي. ولفظ الخارج في القضية ١٠ محمول بقدر ما يثبته برهانها.",
'76E70063':"المراد بلا بشرط هنا هو اللا بشرط القسمي من جهة القيد الزائد: لا يضم القيد ولا يرفع في مقام الاعتبار. وبشرط لا يرفع القيد في تلك الجهة، وبشرط شيء يضمه. وتقرأ القضيتان ٢٢ و٢٣ آثار حمل الوجود بحسب جهة رفع القيد أو ضمه.",
'505F4385':"يبدأ البحث من الانتقال البرهاني نفسه ثم يطبقه على الحس وإثبات العقل المغاير. فالمحمول لا يأخذ قوة تزيد على تمام المواد العاملة في استخراجه، وكل طريق يوزن بحزمته. ويتعين من ذلك بحث تعدد مراكز الحكم وحدود ما تثبته مواده.",
'67175E03':"٩ اذا لم تتحقق ت٣ في جميعها يثبت المحمول الكلي المقابل من غير استخراج شاهد غير مبرهن (م٦، ٧)",
'00F03C9E':"١٧ تفحص نسبة النموذج النفسي الوصفي الى ت٤ (ت٤، ت٥)",
'05152686':"لا يجوز في قبلي ١ أن يقال إن مقدمات الدليل أولية، أو إن سلسلة تبريره تنتهي، أو إن كل برهان له أساس أول، أو إن التسلسل التبريري ممتنع، أو إن الدور التبريري ممتنع. يؤخذ الدليل د من حيث هو دليل معطى على القضية المقصودة فقط، وتترك بنية أصوله ومصدر مقدماته بلا حكم. والمكافئ المنطقي: إذا كان لدينا اشتقاق معطى من السياق جيم إلى أ، فإن التحويل يعمل على الحكم جيم ⊢ أ من غير حكم على منشأ جيم أو على انتهاء سلسلة تبريره، ويعين النص اللاحق مدلول جيم في هذا الاستعمال.",
'404DA9D5':"تتكرر بعض الاعتراضات في مدارس مختلفة مع اختلاف جهة ورودها. اعتراض اللغة مثلا يرجع في كل موضع إلى معيار الحكم العامل فيه وإلى مقدار اختلافه عن معيار المدرسة المعترضة، فيتغير الرد بقدر تغير المادة والجهة.",
'1BCEAAED':"هذا التقدم رتبي لا زماني كما تثبته اللازمة.",
'235EDE92':"هذا المسلك ليس المعتمد في الرد على المجسمة لأن البناء المذكور يستعمل إمكان الوجود، بينما تعيد المبرهنة ١٢ الإمكان إلى إمكان الظهور في الجهة المبحوثة.",
'7B368409':"حتى مع التسليم بالبناء يبقى الظهور مفتقرا إلى العقل من جهة تحققه للعقل. ويعرض الملحق بعد المبرهنة ١٤ في الإلزام ٤ مسلكا آخر في الرد على التجسيم ويفحص دعوى الدور في مادتها.",
'0262C219':"يفصل البحث بين اتحاد الذات بالوجود، وهو فرض يرد في هذا البرهان، وبين لزوم الوجود الرتبي لصحة الحكم.",
'5FAB7BBA':"موضع الالتباس هو الجمع بين نفي وجود الوجود في الخارج وبين التقارير اللاحقة عن عينية الحركة الأعم وتمايز المتحققات في الوصول ٢٠ و١٧ و١٩ وعن أصالة الوجود التحصلي.",
'3308497E':"يفحص البحث العلم الحضوري والعلم الحصولي ويعين جهة الاعتراض على كل منهما ووظيفة التمييز بينهما.",
'4E97C5B1':"إن قيل بالإمكان بديلا في السابعة أعيدت القسمة الرابعة والخامسة على هذا الفرض.",
'6B1B209B':"صحة البرهان لا تتوقف على رسم هندسي، ويثبت القسم ١٣ انطباقه مع اختلاف الهندسة الإقليدية وغيرها.",
'05BA5ED2':"",
'5030585C':"يثبت هنا ترجيح بالأعراض ويثبت نوع آخر هو العلة العقلية المغايرة للعلة العقلية الخاصة بالظهور، وتعين الملحوظة بعد البرهان الفرق بينهما.",
'265803DF':"١ كل حكم كلي يفتقر إلى جهة اشتراك تصحح صدقه (الوصل ٨ في توقف الصدق المفهومي على جهة مشتركة منتزعة).",
'33AF4ED8':"لا يوجد سيلان واحد مطلق. السيلانات المتمايزة بالذات مطلقة من جهة مخصوصة، والإطلاق هنا لا يساوي الإطلاق من جميع الجهات بالمعنى الميتافيزيقي الكلاسيكي كما يحدده القسم الثاني والتنبيهات. ويبحث بعد ذلك امتناع ممتنع العدم من غير جهته.",
'2F01DCB5':"المتحققات تقع موردا لحمل موجود أو متحقق كما ثبت في الوصلين ٨ و٦٫٥، والأنماط جهات حدية يعرف بها الظهور السيلاني. ويحرر الوصل ٣٩ وظيفة النمط في هذا الحد.",
'55705341':"",
'274DCF37':"اعتراض أن: هل الضرورة والخلف متكافئان. الجواب. ١ ق3 مطلوبه التكافؤ بين الضرورة وامتناع المثال المضاد القاطع، ومادة اتجاهه العكسي هي القطع في ق٢ ٨/٣ والتعميم في ٩ وقد ادخل التكافو في ق٣ باشتقاق الاتجاهين (نتيجة من ق٣ ١ الى ٥) ٢ أما نتيجة «قبلي ٣» المحلية، الخطوة 10، فتحمل أن لكل دليل ضرورة تحويلًا إلى صورة الخلف مع حفظ د. ٣ فمحل الأولى مضمون الكلية وشاهد فشلها، ومحل الثانية بنية الدليل المعطى. حفظ النتيجة في صورة رد نقيضها لا يجعل اسم الخلف جزءًا من حد الضرورة.",
'58F566F7':"إن قيل: لا يمكن تصور غير المتناهي فلا يثبت إمكانه. الرد: يكفي تصور القاعدة التوليدية أو الترتيبية التي يكون لكل فرد فيها سابق، ولا يلزم تصور مجموع حاضر متناهي الأطراف، والعجز عن الإحاطة لا يساوي الحكم بالامتناع.",
'4E61A9FC':"٥١ إن كان الله بخطاب سابق لزم إثبات أن الخطاب السابق من الله وأن معناه أن كل خارق في مورد ذلك الخطاب تصديق (بالاستناد إلى ٤٩).",
'112AC24E':"اعتراض أز: البرهان لا يوضح الفرق بين صحة المدخل وتأسيسه. الجواب: الخطوة 1 من قبلي ١ تفترض د بوصفه إثباتا. والخطوة 2 تعلق الحكم على مصدره. فالموضوع هو التحويل المشروط بصحة المدخل، لا إثبات صحة المدخل تأسيسيا.",
'7192C939':"اعتراض ز: يقال ت4 مصادرة. الجواب: ١ مادّة ت4 تعيّن المتعلّق في نفس فعل التقرير (قبلي ١، القضية صفر 1، 2؛ والتعريف 8، 3). ٢ تُستعمل لاستخراج ما عليه الحكم (4)، ولم يُستعمل فيها اسم التقدّم ولا حكمه. ٣ يُستخرج التوقّف بعد اختبار الرفع (12–17). افتراض عين السبق مقدمة في ت4 يقلب ترتيب الاشتقاق؛ ومادّة تعيّن المتعلّق تعمل قبل تطبيق تعريف الرتبة (18).",
'6CE00C94':"م٩ إذا بقيت صلاحيّة بعينها عاملة في تطبيق أو تحيين أو كشف، كانت في جهة التطبيق أو التحيين أو الكشف سابقة في القوام. وفرض توقف عين صلاحيتها على ذلك الفعل يقلب جهة التقدم فيلزم سبقها على نفسها (م٦ وم٨).",
'734CD8A7':"م٩ إذا بقيت صلاحيّة بعينها عاملة في تطبيق أو تحيين أو كشف، كانت في جهة التطبيق أو التحيين أو الكشف سابقة في القوام. وفرض توقف عين صلاحيتها على ذلك الفعل يقلب جهة التقدم فيلزم سبقها على نفسها (م٦ وم٨).",
'1F9CB004':"تبحث القضية ٣٤، في القسم الثاني، الانتقال الذي يثبت به الوجوب الذاتي في نتيجة برهان. ويبدأ البحث من ت١٣، ثم يحصر الانتقال الأخير في الخطوة ٣١ في إثبات الموضوع العيني أو المحمول أو اتحاد الحد الأوسط بالموضوع أو ملازمة الحد الأوسط للنتيجة، وتبحث الخطوات ٣٢–٣٥ كل فرع. وتتناول التنبيهات اللاحقة شروط عموم الحصر.",
'0EBFBE9F':"تنويه في التأسيسية: قبلي ١ يجب أن يكون محايدا عن مذهب التأسيسية.",
'15702E65':"حتى بعد التسليم ببرهان الإمكان أو الحدوث أو غيرهما فمحال إثبات واجب وجود بالذات كما بينا في قضية ٣٤، والنتيجة متوقفة على برهانها.",
'6FE04706':"والوصل ٦ يوافقها، ولكنه يقرر أنه لا يمكن جعل الماهية موضوعا لحكم إلا بإعطائها وجودا رتبيا، في الذهن أو الخارج أو مستترا، وهذا الوجود يحمل عليها بالحمل الشائع لزوميا ولا يكون نفس حقيقتها أو حدها.",
'392C6555':"(الرد مبني على البرهان الكلي الثاني في إثبات أنها ليست آنات، أي أن الآن ليس معدوما)",
'6EB83419':"يبحث الوصل ٢٢ هذه المسألة، ويقرر الوصل ١٧ جهة الوجود بعد نفي التشكيك في الوصل ٥. فكل موجود يختلف وجوده عن الآخر من جهة تعينه. والاطلاق لكل وجود مقيد بجهته، ولا يثبت جهة جامعة للذات إلا بمادتها كما في الوصل ٦ والوصل ١٧.",
'6B0581A6':"6 وإن لم يوجبه لم يستوف تمام تخصيصه، فيثبت استيفاء التخصيص وينتفي في الجهة نفسها (وهذا يخالف م1، م2).",
'738C4713':"القضية وعكسها متناظران في البناء والهدف. وطول الخطوة 11 من العكس ناشئ من تعدد البدائل التفسيرية لتعين الصدور، من عين الربط والمرتبة والحد والعلم والإرادة، إذ يقتضي إبطال العلية الخاصة فحص كل بديل على حدة بالآلية المنطقية نفسها. أما القضية الأولى فتثبت جهة الكفاية مباشرة، والغرض في الطرفين واحد بحسب القسم الثالث.",
'29C4B15D':"9 لنفرض مثال أطول من: س أطول من ص وس أقصر من ع مع ثبات طول س نفسه. فهذا يثبت إمكان نسب خارجية مختلفة مع ثبات الطرف الأول (بالاستناد إلى ت14). فإما أن العلم من هذا السنخ بعينه، أو يتضمن ت2 (حصر). فإن كان من هذا السنخ لم يتضمن بذاته تميز المعلوم عند العالم، فيخرج عن العلم التفصيلي المحدد. وإن تضمن ت2 عاد ت5 وت6. فيبطل قياس العلم التفصيلي بالتسمية الخارجية من جهة التعيين المعرفي (بالاستناد إلى ت2، ت5، ت6، ت14).",
'20BE8D6A':"١٣٦ وصف الحدث بأنه مطابق لعلامة النبي الصادق من جميع الجهات المعتبرة يفترض وجود معيار سابق معلوم للعلامة (بالاستناد إلى ١٣٠).",
}

TRANSITIONS=[
 (re.compile(r'(?:(?<=^)|(?<=[.!؟؛:]\s))(?:لذلك|لهذا|وبذلك|ومن هنا|وعليه|وعلى هذا الأساس|وبناء عليه|في ضوء ذلك|ومن ثم)(?=\s|[،,:؛])'), ''),
 (re.compile(r'(?:(?<=^)|(?<=[.!؟؛:]\s))والحاصل(?=\s|[،,:؛])'), 'النتيجة'),
 (re.compile(r'\bبمعنى آخر\s*[:：]?\s*'), ''),
]

TEXT_SUBS=[
 (re.compile(r'\\bبشكل كامل\\b'), ''),
 (re.compile(r'\(وهو سنبين هنا انه محال\)'), '(وهو محال بحسب البرهان الجاري)'),
 (re.compile(r'\(سنوضح معنى وجودات والإلتباس اللفظي\)'), '(والمراد بالوجودات هنا المتحققات العينية)'),
 (re.compile(r'\(سنبين أن جهة الإطلاق ليست يعني مطلق من كل جهات بالمعنى الميتافيزيقي الكلاسيكي في القسم الثاني والتنبيهات\)'), '(وجه الإطلاق هنا مخصوص بالجهة التي يحددها القسم الثاني والتنبيهات)'),
]

def all_paragraphs(xml):
    parser=expat.ParserCreate(namespace_separator=' ')
    stack=[]; pstack=[]; out={}; ordinal=0
    def start(tag,attrs):
        nonlocal ordinal
        stack.append((tag,parser.CurrentByteIndex))
        if tag!=WORD+'p': return
        ordinal+=1
        pid=attrs.get(PARA_ID)
        key=pid or f'@{ordinal}'
        pstack.append(key)
        out[key]=P(key,pid,ordinal,parser.CurrentByteIndex)
    def end(tag):
        _,off=stack.pop()
        if tag==WORD+'p':
            key=pstack.pop()
            out[key].stop=parser.CurrentByteIndex+len(b'</w:p>')
        if tag!=WORD+'t' or not pstack:return
        key=pstack[-1]
        a=xml.index(b'>',off)+1;b=parser.CurrentByteIndex
        out[key].runs.append((a,b))
    parser.StartElementHandler=start;parser.EndElementHandler=end;parser.Parse(xml,True)
    return out

def text_of(xml,p):
    return ''.join(unescape(xml[a:b].decode('utf-8')) for a,b in p.runs)

def span_changes(xml,p,start,end,replacement):
    vals=[unescape(xml[a:b].decode('utf-8')) for a,b in p.runs]
    full=''.join(vals)
    assert 0<=start<=end<=len(full),(p.key,start,end,len(full))
    if start==end:
        if not p.runs:return []
        # Insert into the run containing start, or the final run.
        pos=0
        for a,b in p.runs:
            old=unescape(xml[a:b].decode('utf-8'));hi=pos+len(old)
            if start<=hi:
                k=start-pos
                return [(a,b,escape(old[:k]+replacement+old[k:]).encode('utf-8'))]
            pos=hi
        return []
    touched=[];pos=0
    for a,b in p.runs:
        old=unescape(xml[a:b].decode('utf-8'));lo=pos;hi=lo+len(old);pos=hi
        if hi<=start or lo>=end:continue
        touched.append((a,b,old,lo,hi))
    assert touched,(p.key,start,end)
    changes=[]
    if len(touched)==1:
        a,b,old,lo,hi=touched[0]
        changes.append((a,b,escape(old[:start-lo]+replacement+old[end-lo:]).encode('utf-8')))
        return changes
    a,b,old,lo,hi=touched[0];changes.append((a,b,escape(old[:start-lo]+replacement).encode('utf-8')))
    for a,b,old,lo,hi in touched[1:-1]:changes.append((a,b,b''))
    a,b,old,lo,hi=touched[-1];changes.append((a,b,escape(old[end-lo:]).encode('utf-8')))
    return changes

def multi_span_changes(xml,p,replacements):
    """Apply non-overlapping character replacements while preserving every w:t run."""
    vals=[unescape(xml[a:b].decode('utf-8')) for a,b in p.runs]
    bounds=[];pos=0
    for i,((a,b),old) in enumerate(zip(p.runs,vals)):
        lo=pos;hi=lo+len(old);pos=hi
        bounds.append((i,a,b,lo,hi,old))
    ops={i:[] for i in range(len(bounds))}
    for start,end,repl in replacements:
        assert 0<=start<=end<=pos,(p.key,start,end,pos)
        touched=[x for x in bounds if not (x[4]<=start or x[3]>=end)]
        assert touched,(p.key,start,end)
        first=touched[0][0]
        for i,a,b,lo,hi,old in touched:
            x=max(start,lo)-lo;y=min(end,hi)-lo
            ops[i].append((x,y,repl if i==first else ''))
    changes=[]
    for i,a,b,lo,hi,old in bounds:
        if not ops[i]:continue
        new=old
        last=len(old)+1
        for x,y,repl in sorted(ops[i],reverse=True):
            assert y<=last,(p.key,i,x,y,last)
            new=new[:x]+repl+new[y:]
            last=x
        if new!=old:
            changes.append((a,b,escape(new).encode('utf-8')))
    return changes

def structural(xml):
    root=ET.fromstring(xml)
    return {
      'math':[ET.tostring(x) for x in root.iter(M+'oMath')],
      'bookmarks':[ET.tostring(x) for x in root.iter(W+'bookmarkStart')],
      'fields':[ET.tostring(x) for x in root.iter(W+'fldChar')],
      'instr':[ET.tostring(x) for x in root.iter(W+'instrText')],
      'sections':[ET.tostring(x) for x in root.iter(W+'sectPr')],
    }

def patch(src:Path,dst:Path,report:Path):
    with ZipFile(src) as zin:
        xml=zin.read(DOC);before=structural(xml);ps=all_paragraphs(xml)
        changes=[];records=[]
        for key,p in ps.items():
            old=text_of(xml,p)
            if not old:continue
            if p.para_id in FULL:
                new=FULL[p.para_id]
                if new!=old:
                    changes.extend(span_changes(xml,p,0,len(old),new))
                    records.append({'key':key,'para_id':p.para_id,'ordinal':p.ordinal,'kind':'contextual_full','old':old,'new':new})
                continue
            # Proof rows and objection/reply bodies may use inferential connectives functionally.
            # They are cleaned only by an explicit contextual FULL rewrite, never by lexical deletion.
            if re.match(r'^\\s*(?:[٠-٩0-9]+|[متق]\\s*[٠-٩0-9]+|اعتراض\\b|الجواب\\b|بالخلف\\b|لنفرض\\b)',old):
                continue
            local=[]
            for rg,repl in TEXT_SUBS+TRANSITIONS:
                for m in rg.finditer(old):
                    local.append((m.start(),m.end(),repl,m.group(0)))
            # non-overlap, longest first at same start
            picked=[];end=-1
            for a,b,repl,match in sorted(local,key=lambda x:(x[0],-(x[1]-x[0]))):
                if a<end:continue
                picked.append((a,b,repl,match));end=b
            if picked:
                changes.extend(multi_span_changes(xml,p,[(a,b,repl) for a,b,repl,_ in picked]))
                records.append({'key':key,'para_id':p.para_id,'ordinal':p.ordinal,'kind':'local_patterns','matches':[x[3] for x in picked]})
        # prevent overlapping byte edits
        ordered=sorted(changes);last=-1
        for a,b,new in ordered:
            assert a>=last,(a,last)
            last=b
        parts=[];end=0
        for a,b,new in ordered:
            parts.extend((xml[end:a],new));end=b
        revised=b''.join([*parts,xml[end:]])
        assert structural(revised)==before
        with ZipFile(dst,'w') as zout:
            zout.comment=zin.comment
            for member in zin.infolist():
                zout.writestr(copy(member),revised if member.filename==DOC else zin.read(member.filename))
    with ZipFile(src) as a,ZipFile(dst) as b:
        assert b.testzip() is None and a.namelist()==b.namelist()
        for n in a.namelist():
            if n!=DOC:assert a.read(n)==b.read(n),n
    result={'status':'verified','paragraphs_changed':len(records),'changes':len(changes),
            'contextual_full_rewrites':sum(x['kind']=='contextual_full' for x in records),
            'local_pattern_paragraphs':sum(x['kind']=='local_patterns' for x in records),
            'records':records,'math_preserved':True,'bookmarks_preserved':True,'fields_preserved':True,'sections_preserved':True}
    report.parent.mkdir(parents=True,exist_ok=True);report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:v for k,v in result.items() if k!='records'},ensure_ascii=False))

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('src',type=Path);ap.add_argument('dst',type=Path);ap.add_argument('--report',type=Path,required=True)
    a=ap.parse_args();patch(a.src,a.dst,a.report)
