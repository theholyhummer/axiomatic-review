"""Remove two redundant Q20 page cuts and erroneous root rail, retain original branch guard."""
from copy import deepcopy
from hashlib import sha256
from lxml import etree as E
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
BREAK='5c1991f558721400dc3a54dd606e362bec23d5abf3b7194818aed8ddf5d1a4e9'
P38_OLD='f53a79be1796a697ccaee603c03b95adf7b214f90364760a6a02443299a673aa'
P38_NEW='477a0797ef8bca89c9b7a32f07b6e949109650dde96ef98352f5761b3ef3f26f'
P36_OLD='e315871c39496f78286bf2812487547b127306d6aad9d2ec94eaf3edd15971ba'
P36_NEW='99150ecc8e7aa274868fee9e678358f63c0237df7ee4c8f8cc64c2f04a1e149e'
RAIL='03267a898a68cb816e1d2d47cf02ffbf47d0334f9fa555b285135801da4eb6ed'
P37='1dc41bfd8728ce1e2023f51946e154e38779d259bd5eef2e33dfd912f30111fd'
# Exact late generated (pre-schema) pPr ordering and rail serialization.
# The same semantic layout is checked before, and after, schema repair.
PRE_P37='fa2eef5773f6ae73b550c848549f79222ad116e1b2679d7e0a69866a1b0d44f0'
PRE_P36_OLD='3ed06217b095dafb5a9e71702d45ac0252860e06e7bec24276bd1613c66f2659'
PRE_P38_OLD='cc78c3958682286fc8e549e15480246d0ee1488d7cbb7bc3d29b7bb25adfbdc8'
PRE_P38_NEW='9bdaa3b8018dc98bf16ac533543851747f01cc3ab857b2883472197320eab100'
PRE_RAIL='2e27c565a062ffde0cb8c30fabb2d0f78de6e2a65dc80cde28a5f93cabf51ec7'
GEOMETRY=('53103983e2697ced37aca47cb41ea23f315815f39451e104c01bd302b588d89f','1c1ddb280af75069bbaeeae69db67b868460805a289c1f240b135ab3dacb2669','89ea188033f8b298ba30cbc35f02fa7910f1f404558dd41a86817756c546201f')
def h(p):return sha256(E.tostring(p,method='c14n',exclusive=True)).hexdigest()
def apply_q20_page_flow(root,*,reverse=False):
    body=root.find(W+'body')
    ps={p.get(A):p for p in body if p.get(A)}
    p36,p37,p38=map(ps.__getitem__,('22AB6E6F','25B84FEC','2ADEE208'))
    assert p37.getnext() is p38
    keep=p38.getnext();assert h(keep)==BREAK
    next_=keep
    for fingerprint in GEOMETRY:
        next_=next_.getnext();assert h(next_)==fingerprint
    assert next_.getnext().get(A)=='16F7F15C'
    p36pr=p36.find(W+'pPr');p37pr=p37.find(W+'pPr');p38pr=p38.find(W+'pPr')
    profile=h(p37pr)
    assert profile in (P37,PRE_P37),("unknown Q20 page-flow pPr profile",profile)
    p36old,p38old,p38new,railhash,insert_pos=(P36_OLD,P38_OLD,P38_NEW,RAIL,1) if profile==P37 else (PRE_P36_OLD,PRE_P38_OLD,PRE_P38_NEW,PRE_RAIL,len(p36pr))
    rail=p37pr.find(W+'pBdr');assert h(rail)==railhash
    oldbreak=p36.getnext()
    if oldbreak is p37:
        assert h(p36pr)==P36_NEW and h(p38pr)==p38new
        assert p36pr.find(W+'pBdr') is None and p38pr.find(W+'pageBreakBefore') is None
        if not reverse:return 0
        body.insert(body.index(p36)+1,deepcopy(keep))
        p36pr.insert(insert_pos,deepcopy(rail))
        p38pr.insert(1,E.Element(W+'pageBreakBefore'))
        assert h(p36pr)==p36old and h(p38pr)==p38old
        assert h(p36.getnext())==BREAK and p36.getnext().getnext() is p37
        return 3
    assert h(oldbreak)==BREAK and oldbreak.getnext() is p37
    assert h(p36pr)==p36old and h(p38pr)==p38old
    assert h(p36pr.find(W+'pBdr'))==railhash
    assert p38pr.find(W+'pageBreakBefore') is not None
    if reverse:return 0
    body.remove(oldbreak);p36pr.remove(p36pr.find(W+'pBdr'));p38pr.remove(p38pr.find(W+'pageBreakBefore'))
    assert p36.getnext() is p37 and h(p36pr)==P36_NEW and h(p38pr)==p38new
    assert p38.getnext() is keep
    return 3
