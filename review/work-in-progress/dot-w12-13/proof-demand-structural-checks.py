import json
# Distinct times, each exactly one first carrier, no numerically identical carrier at all times.
times=(0,1); carriers=('h0','h1')
first={(0,'h0'):True,(0,'h1'):False,(1,'h0'):False,(1,'h1'):True}
per_time_unique=all(sum(first[t,x] for x in carriers)==1 for t in times)
one_for_all=any(all(first[t,x] for t in times) for x in carriers)
assert per_time_unique and not one_for_all
# Zero intrinsic width does not imply zero span of positions. No physical claim.
points=(0,3); sizes=(0,0)
assert sum(sizes)==0 and max(points)-min(points)>0
# Ancient power represented as available; designated output at one point only.
# This does not assert temporal ontology or the truth of Bāqillānī's doctrine.
available={t:True for t in times}; chosen={t:t==1 for t in times}
effect={t:available[t] and chosen[t] for t in times}
assert all(available.values()) and list(effect.values())==[False,True]
print(json.dumps({'unique_per_time':per_time_unique,'one_and_the_same_for_all_times':one_for_all,'sum_intrinsic_widths':sum(sizes),'positional_span':max(points)-min(points),'power_available_all_times':all(available.values()),'effect_at_each_time':effect,'interpretation':'Three finite logical diagnostics; not proof of actual multiple first carriers, physical point atomism, or temporal divine causation.'},indent=1))
