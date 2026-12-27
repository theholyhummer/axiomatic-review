"""
Finite structural diagnostic, not a proof of metaphysical existence.
Checks why W12 steps 9/10 and 17/23 do not follow without material premises.
"""
import itertools,json
entities=(0,1); forms=('F','G')
accepts={(x,f):True for x in entities for f in forms}
common_role={x:'first-acceptance' for x in entities}
same_profile=all(accepts[(0,f)]==accepts[(1,f)] for f in forms)
nonblocking=all(accepts.values())
distinct=entities[0]!=entities[1]
assert same_profile and nonblocking and distinct
# Distinct positions in an ordering / role: no extra feature differences; finite model shows logical insufficiency.
# Conditional cycle contradiction when strict precedence is irreflexive and transitive.
cycle_models=[]
for bits in itertools.product([False,True],repeat=4):
 R={(x,y):bits[2*x+y] for x in entities for y in entities}
 irref=all(not R[(x,x)] for x in entities)
 trans=all(not(R[(x,y)] and R[(y,z)]) or R[(x,z)] for x,y,z in itertools.product(entities,repeat=3))
 if irref and trans and R[(0,1)] and R[(1,0)]:cycle_models.append(R)
assert not cycle_models
result={'same_full_acceptance_profile':same_profile,'no_blocking':nonblocking,'distinct_ids':distinct,'strict_precedence_cycle_models':len(cycle_models),'interpretation':'countermodel to the universal inference from identical functional acceptance profile to numerical identity; no claim of actual prime matter entities. Strict cycle impossible when material precedence premises are both proven.'}
print(json.dumps(result,ensure_ascii=False,indent=1))
