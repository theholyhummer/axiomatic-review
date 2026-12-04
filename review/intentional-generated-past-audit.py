#!/usr/bin/env python3
"""Exhaustive finite test of the local withdrawal/grounding implications."""
from itertools import product
import json

nodes = set(range(12))
mental = set(range(4,12))
rules = [({0,1},4),({4},5),({2,5},6),({3,5},7),
         ({6},8),({7},9),({0},10),({10},11)]
prior = {(a,b) for ps,b in rules for a in ps} | {(0,b) for b in mental}
for k in nodes:
    for a,b in product(nodes, repeat=2):
        if (a,k) in prior and (k,b) in prior:
            prior.add((a,b))
assert all(a < b for a,b in prior)
assert all((a,c) in prior for a,b in prior for d,c in prior if d == b)
subsets = [{n for n in nodes if i & (1<<n)} for i in range(1<<12)]
def step(origins, actual):
    return origins | {b for ps,b in rules if ps <= actual}
worlds = []
for bits in product((False,True),repeat=3):
    origins = {0} | {n for n,on in enumerate(bits,1) if on}
    assert not origins & mental
    current = set(origins)
    while True:
        next_set = step(origins,current)
        if current == next_set:
            break
        current = next_set
    solutions = [s for s in subsets if s == step(origins,s)]
    assert solutions == [current]
    assert all(a in current for a,b in prior if b in current)
    assert all((0,n) in prior for n in current & mental)
    assert (5 in current) == (4 in current)
    assert {0,10,11} <= current
    worlds.append(dict(origins=sorted(origins),present=sorted(current)))
assert any(5 in w["present"] and not ({6,7}&set(w["present"])) for w in worlds)
assert any({5,6,7} <= set(w["present"]) for w in worlds)
assert any(4 not in w["present"] and 5 not in w["present"] for w in worlds)
print(json.dumps({"candidate_subsets_checked":len(worlds)*len(subsets),
 "unique_exact_solutions":len(worlds),"rules":[[sorted(p),r] for p,r in rules],
 "prior":sorted(prior),"worlds":worlds},indent=2))
