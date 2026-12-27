import itertools,json
# All admissible forms accepted on both carriers, differing strength or identity.
# This only checks a claimed implication in a formal interpretation, not actual
# existence or the physical status of a degree of receptivity.
carriers=(0,1); forms=('a','b'); degrees={0:1,1:2}
profile={(x,f):True for x in carriers for f in forms}
assert degrees[0]!=degrees[1]
assert all(profile[x,f] for x in carriers for f in forms)
assert all(profile[0,f]==profile[1,f] for f in forms)
# Counting the same object in two syntactic positions does not create distinct identity.
a='object'; b=a
assert 2==len([a,b]) and 1==len(set([a,b]))
print(json.dumps({'degrees_differ':True,'no_form_blocked':True,'full_acceptance_profiles_equal':True,'two_positions_one_entity':True,'interpretation':'Numerical count of labels is not an existential proof of distinct identity; unequal degree does not logically imply blocking a member in unqualified acceptance domain. No claim that such degrees exist in actual prime matter.'},indent=1))
