# اصلاح الوصل 34 على كامل شرط الهوية

الصورنة القديمة عرفت RealTime اختصارا من Flow فكانت الهوية تعريفية وكان اعتراض التدقيق الصارم صحيحا

الاصلاح الجديد يفصل الطرفين كعنصرين مستقلين من ConstitutiveTemporalProfile ثم يعرف شرط الصدق القوامي بثلاثة مكونات الرتبة والفعلية والنسبة

truth_condition_is_injective يثبت ان تساوي شرط الصدق القوامي يستلزم هوية الملفين من غير propext ومن غير تعريف الطرفين كنوع واحد

real_time_is_flow_from_same_constitutive_truth_condition يثبت المطلوب باء من الوصل 34 بوصفه هوية في جهة الرتبة السيلانية المحفوظة

ApparentTime و MeasuredTime يفصلان الزمان الظاهر والزمان المقيس عن المرجع القوامي مع حفظ المصدر السيلاني

apparent_time_preserves_real_source

measured_time_preserves_apparent_and_real_source

conceptual_or_verbal_difference_preserves_referent

تثبت ان اختلاف المفهوم او اللفظ او الالحاق القياسي لا يولد مرجعا زمانيا قواميا ثانيا

arbitrary_time_assignment_countermodel_fails_same_truth_condition يثبت ان نموذج التدقيق السابق لدالة زمن اعتباطية لا يحقق مقدمة تساوي شرط الصدق القوامي في المتن ولذلك لا يكون نموذجا لمقدمات الوصل

اجتاز الملف formal/W34FullPremiseRepair.lean فحص Lean الشامل في التشغيل 47743852536 بلا axioms

تستعمل هذه الحزمة مع نواة الحركة السابقة في ConnectionFourteenMotionAndThirtyFourClosure لتغطية ضبط الزمان الحقيقي والظاهر والمقيس وحفظ المصدر السيلاني والهوية المرجعية في الجهة المقصودة
