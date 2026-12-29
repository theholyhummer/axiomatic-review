"""Manually read exact C0/C5 proof paragraphs and critique's verified maps.
A scope here denotes a stated conditional supposition or actual local hypothesis,
not a test of the truth of the conclusion. Every root/conditional context closes
before a new independent context. No rail solely because a disjunction exists.
Ordinary synthesis is unscoped. Actual branches may contain separate subcases.
"""
# (start,end,kind). 'root' is explicitly stipulated domain; 'ctx' actual
# conditional branch or explicit local premise; 'leaf' separately stipulated
# sibling alternative with result. Single paragraph inline alternatives do not
# receive a false common rail merely because several alternatives are in it.
SCOPES={
'34CDEDFD':{
'root':[(2,32)],
'ctx':[(5,7),(12,13),(14,15),(17,18),(19,20),(21,22),(28,29),(30,31),(36,37),(38,39),(40,41),(45,46),(49,50),(51,52)],
'leaf':[4,6,7,9,10,16,23,24,25,26,27,32,42,43,44,47,48],
'synthesis':[33,34,35,55,56,57,58,59,60],
},
'33F7ECEB':{
'root':[(2,187)],
'ctx':[(5,7),(13,15),(19,23),(21,23),(25,28),
 (31,34),(35,37),(38,40),(41,43),(44,46),(47,49),(50,52),(53,55),(56,58),(59,61),(62,65),(66,68),(69,71),(72,74),(76,78),
 (80,90),(92,95),(97,104),(103,104),(106,110),(108,109),(111,115),(113,114),(116,122),(118,121),
 (123,147),(140,142),(144,145),(146,147),(149,152),(153,156),(157,160),(161,164),(165,170),(168,170),(171,186)],
'leaf':[4,6,7,9,10,12,14,15,17,18,20,22,23,27,28,32,33,34,36,37,39,40,42,43,45,46,48,49,51,52,54,55,57,58,60,61,63,64,65,67,68,70,71,73,74,77,78,82,83,99,100,101,102,110,115,120,121,122,125,126,128,129,141,142,151,152,155,156,159,160,163,164,167,169,170,173,175,177,178,180,182,183,184,185,186],
'synthesis':[24,29,79,91,96,105,148,187,188,189],
},
'2078A395':{
'root':[(3,19)],
'ctx':[(5,10),(11,16),(12,14),(28,29),(47,49),(59,60)],
'leaf':[7,8,9,10,13,14,15,16,18,19,22,23,25,26,27,30,35,36,37,39,40,42,43,44,48,49,50,51,52,58,62,63,64,66,67],
'synthesis':[20,33,53,54,55,56,68,69],
},
'65F7B9EF':{
'root':[(1,8),(10,21),(23,26),(29,43),(45,50),(52,55),(56,64),(65,68),(69,74),(75,78),(79,87),(89,92),(93,98),(99,107),(108,114),(116,126),(128,132),(134,138),(140,143),(145,151),(153,157),(159,163),(165,172),(174,188),(190,194),(196,200),(202,207),(209,212),(213,216),(217,220),(221,225),(227,239)],
'ctx':[(5,8),(13,21),(15,17),(18,20),(33,34),(39,43),(41,43),(42,43),(47,49),(58,60),(72,74),(81,83),(95,97),(101,103),(121,123),(204,206)],
'leaf':[3,4,6,7,8,12,14,16,17,19,20,21,25,26,31,35,36,37,38,40,48,49,50,54,55,59,60,61,63,64,67,68,71,73,74,77,78,82,83,84,86,87,91,92,96,97,98,102,103,104,106,107,110,111,113,114,118,119,120,122,123,125,126,130,131,136,137,138,142,143,147,148,150,151,155,156,161,162,167,168,171,172,176,177,179,180,182,183,185,186,187,192,193,198,199,205,206,207,211,212,215,216,219,220,223,224,229,230,232,233,235,236,238,239],
'synthesis':[9,22,27,28,44,51,88,115,127,133,139,144,152,158,164,173,189,195,201,208,226,240,241],
},
}
# Every existing nested continuation structure explicitly classified. 
# 'from' is the source nested row's first numbered p. 'pre'/'post' become
# ordinary rows, 'left'/'right' retain genuine binary sibling branch table.
# Some borrow an adjacent original row to correct displayed sibling group.
# A nonbinary/inline false connector is removed, not replaced arbitrarily.
NESTED={
'34CDEDFD':[{'from':29,'consume':[29,30,31,32],'linear':[29,30,31,32], 'reason':'28 disjunction: both alternatives answered inline in 29; 30–32 independent objections; two graphical branches were false, remove two blank connectors.'}],
'33F7ECEB':[{'from':77,'consume':[77,78],'left':[77],'right':[78],'pre':[],'post':[],'reason':'76 actual binary whether other source explains this specific issuance; existing genuine sibling branches.'},
 {'from':140,'consume':list(range(140,148)),'pre':[140],'left':[141],'right':[142],'post':list(range(143,148)),'reason':'140 actual disjunction, 141/142 its two alternatives; 143 synthesis and 144–147 distinct later objections outside split.'}],
'2078A395':[{'from':14,'consume':list(range(14,20)),'pre':[14,15,16,17],'left':[18],'right':[19],'post':[],'reason':'17 actual binary on external actualization, 18/19 sibling branches; prior 14–16 belong earlier issue.'},
 {'from':25,'consume':[25,26],'linear':[25,26],'reason':'24 has three alternatives 25/26/27; former two-arm diagram omitted 27, remove misleading purely graphical pair and retain all three as separately scoped linear cases.'},
 {'from':59,'consume':[58,59,60],'pre':[],'left':[58],'right':[59,60],'post':[],'reason':'57 matching or nonmatching actual binary: 58 positive branch, 59–60 negative branch; move original preceding 58 into true left branch.'},
 {'from':66,'consume':[66,67,68,69],'pre':[],'left':[66],'right':[67],'post':[68,69],'add_return':True,'reason':'65 two actual branches 66/67; 68/69 syntheses outside. Add justified common return before synthesis because source had only split.'}],
'65F7B9EF':[{'from':25,'consume':list(range(25,31)),'pre':[],'left':[25],'right':[26],'post':[27,28,29,30],'reason':'24 binary external actualization; only 25/26 siblings; 27–28 synthesis, 29–30 new explicit supposition outside.'},
 {'from':40,'consume':[40,41,42,43],'pre':[],'left':[40],'right':[41,42,43],'post':[],'reason':'39 actual binary identity of meanings; 40 first, 41–43 second with hypothetical instance 42 and result43; move adjacent 43 to branch before 44 synthesis.'},
 {'from':86,'consume':[86,87],'pre':[],'left':[86],'right':[87],'post':[],'reason':'85 actual binary realized or unrealized; preserve existing genuine siblings.'},
 {'from':113,'consume':[113,114],'pre':[],'left':[113],'right':[114],'post':[],'reason':'112 actual binary whether related object realized; preserve existing genuine siblings.'},
 {'from':180,'consume':list(range(180,189)),'pre':[180,181],'left':[182],'right':[183],'post':[184,185,186,187,188],'reason':'181 actual binary on realized occurrence; 182/183 siblings; 180 preceding case and 184–188 separate chain analysis outside.'}],
}
