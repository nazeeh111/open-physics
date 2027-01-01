# Reference results for the proof checks

Use this page to compare a fresh calculation with the results cited in the proofs. The links lead back to the arguments. Each entry gives selected counts or conclusions, with local filenames and timing information omitted. A successful count alone cannot certify the branches of a search. The [reproduction guide](RUN.md) identifies the checks to run.

## Check grids

Two independent enumerations of the possible [tilted grids](TILTED.md) give the same 116 surviving classes. The [cube](HEIGHT4.md), [diagonal](RECTANGULAR.md) and general checks together verify 258,615 RUP steps per reader.

| Check | Expected result |
|---|---|
| Height four | 289 directions, core of 205, 3,411 missed-basis lists, 89,882 and 38,189 proof steps |
| Diagonal | 533 metrics, 485 empty cores, 37 colourings, 4 embeddings, 5 trees totalling 5,983 nodes, 58,640 and 30,301 proof steps |
| First general enumeration | 3,349,407 local choices, 2,071,605 distinct matrices, 1,113 surviving matrices before symmetry |
| Second general enumeration | 3,164,968 shared rays removed, 169,517 colourings, 14,922 local choices left before symmetry |
| Terminal list | 11 diagonal cases, 52 cube embeddings, 53 proof sections with 41,603 steps |
| [Direct recovery](METRIC.md) | 9,054 overlapping basis pairs across the 116 cores |

## Check pentagons

The [two pentagons](PENTAGONS.md) give 435 nonempty partial matchings in seven orbits, plus ten cases with no such edge. The 17 trees contain 19,764,024 words. The checks count 3,917,009 sign contradictions, 726,312 angular rejections, 3,025,694 requests for neighbours and 12,095,009 marking disjunctions. Five altered streams fail.

## Check stars

The [multiple threefold-ray calculation](STARS.md) verifies 251 continuations with 11,398,922 words, including 1,659,149 sign contradictions, 396,981 projection rejections, 366,260 side disjunctions and 1,861,622 blocker disjunctions. No further geometric obligation remains in those continuations. Six altered streams fail.

## Check tetrahedral symmetry

The [two tetrahedral calculations](TETRAHEDRAL.md) each find exactly one uncolourable case out of 90 with a repeated magnitude in the single large orbit. At two large orbits the Python check uses 629 order representatives. The C++ check compares inequalities directly. Both reach the same ten words. The proof finishes with the algebraic exclusions in the text, including two strict ratio comparisons. The Peres example has 33 rays, 72 edges and 16 bases. Each deletion admits a marking.

## Check all22recheck

[A permanently marked ray needs at least 23 rays](ONE.md)

~~~text
25 rays in H, 54 pairs, 14 bases. All eight colourings mark (0,0,1).
r21 980a1348cf3de2075a3a19df872d6a8b2e249daf5f85f8c503335bef7353faf3 END 21 positions 19612 roots 378851 checked 378851 words 10063332 early 255691 signs 2445512 angle 26 markings 5493841 degree 668368 order 1199894 graphs 0 holes 0
price22-9-9-0-1 f0574fec75727494207344e1483f12edc52a9e30eb969692ed0dca262e8a1876 END 22 positions 45 roots 504 checked 504 words 44313658 early 466 signs 7540421 angle 0 markings 18414819 degree 11872692 order 6485260 graphs 0 holes 0
price22-10-10-0-1 d03f28691aa3ede8045d6cc00517e9e79d9ef63a3a5dfd022cb478fcbc979b0b END 22 positions 782 roots 11646 checked 11646 words 28977042 early 10997 signs 7408374 angle 0 markings 11600640 degree 6752053 order 3204978 graphs 0 holes 0
price22-11-11-0-1 90e348bd6ace21553e99bfc4b8f60ef024b47f2efe219955765e1c20999cd3f9 END 22 positions 6374 roots 113242 checked 113242 words 8394722 early 103778 signs 2635132 angle 0 markings 2991656 degree 1852426 order 811730 graphs 0 holes 0
price22-12-21-0-1 e96b90ebb7f8f7bdb10a125afa10c913e29a7d186635c764ce058488d9b95125 END 22 positions 68988 roots 1447078 checked 1447078 words 4500912 early 711743 signs 1798380 angle 8 markings 1029615 degree 814977 order 146171 graphs 18 holes 0
All 18 rows excluded by products. SHA256 f7f4d1feef6f983cb6dbfcdd0e6fbea0cf28daafec4898d377539d25e5b7fa01 42eac3c7c8b22a335eaa208d56fdc7c57d752a40e7e109e5fdc1b6d0c5302585
All cases through 22 {'positions': 95801, 'roots': 1951321, 'words': 96249666, 'graphs': 18}
~~~

## Check all28b

[What the order-28 data prove](ORDER28.md)

~~~text
direct 135000 {'P': 134962, 'S': 38}
direct 140000 {'P': 139954, 'S': 46}
direct 145000 {'P': 144905, 'S': 95}
direct 150000 {'P': 149905, 'S': 95}
END 153991 geometric exclusion proofs verified {'P': 153895, 'S': 96}
~~~

## Check allangles

[How much of the lower bound has been checked?](AUDIT.md)

~~~text
Linear example, 74 zero nonedges. Of these 74 are joined by length-three paths.
eleven 232 {'excluded': 232, 'one': 232, 'rounds': 1}
built 19 {'excluded': 19, 'one': 2, 'rounds': 1}
order28-linear 43 {'excluded': 39, 'one': 18, 'rounds': 87}
cap-passes 200 {'excluded': 199, 'one': 12, 'rounds': 6}
One-ray minimum 10/9 present in the four collections True
one-ray-one-base 1 {'excluded': 1, 'one': 0, 'rounds': 1}
real 50 {'excluded': 0, 'one': 0, 'rounds': 100}
494 cases checked with 510 interval leaves distinct graph6 rows 494
~~~

## Check angles

[How far two marked rays can force a contradiction](ANGLES.md)

~~~text
Four steps, threshold 5773000000 / 10000000000 cells 5256 minimum strict sum margin 158852013 / 10000000000
Five steps, threshold 7000000000 / 10000000000 cells 73728 minimum strict sum margin 146373156 / 10000000000
~~~

## Check arcs

[A forbidden mark needs nine other bases](NINE.md)

~~~text
Table 3 P L B C 100000000012 89418754550 88546262452 485674784 checked intervals 5289 depth 10
Table 4 P L B C 100000000014 89000341586 88788620592 445812166 checked intervals 5175 depth 10
Table 5 P L B C 100000000012 87405088695 89216867955 314758474 checked intervals 4175 depth 9
Minimum contacts (29 means more than available) [29, 29, 29, 27, 26, 27, 29, 29, 29]
The only possibilities after the four-pair test are 3 or 4 pairs.
~~~

## Check avoid

[Six bases away from a plane containing no right angle](EMPTYPLANE.md)

~~~text
Number of allowed markings by prescribed omissions in the plane
(8, 10) 6
(8, 15) 6
(8, 18) 6
(10, 15) 7
(10, 18) 7
(15, 18) 7
(8, 10, 15) 2
(8, 10, 18) 3
(8, 15, 18) 3
(10, 15, 18) 3
13 sizes and partitions with five bases outside and at least eleven overall
28 (6,)
30 (7,)
29 (1, 5)
31 (1, 6)
29 (2, 4)
31 (2, 5)
29 (3, 3)
31 (3, 4)
30 (1, 1, 4)
30 (1, 2, 3)
30 (2, 2, 2)
31 (1, 1, 1, 3)
31 (1, 1, 2, 2)
~~~

## Check azimuth

[Six bases away from a private ray’s perpendicular plane](AZIMUTH.md)

~~~text
Checked 0 0 cumulative 89610 words 1128272 graphs 0
Checked 1 0 cumulative 488592 words 4049656 graphs 0
Checked 2 0 cumulative 1600864 words 13554183 graphs 0
Checked 3 0 cumulative 2728224 words 23771132 graphs 248
Checked 4 0 cumulative 3875779 words 42771940 graphs 11675
Checked 5 0 cumulative 4974481 words 53189467 graphs 32179
Checked 5 1 cumulative 5858903 words 57278060 graphs 37187
END 5858903 roots 5858903 checked 57278060 words 44174417 markings 13066456 conflicts 37187 graphs
~~~

## Check bound26

[Counting possible families of bases](CENSUS.md) · [An independent exclusion through 25 rays](LOWER.md)

~~~text
passed 1116 mass equalities, 73401161 connected structures, 185937 collision comparisons
~~~

## Check bound26-input

[Counting possible families of bases](CENSUS.md)

~~~text
Basis inventory 43259e2ecf34ae0783e7322006299065f1f4c8c6b3c25c00bd8b509b3484993b
~~~

## Check bridge3

[How far a smaller set would have to move from the cube](OUTSIDE.md)

~~~text
Common cover (275, 529, 666)
high 0 unfixed 3 cases 1
high 1 unfixed 0 cases 1
high 2 unfixed 0 cases 2
END 3 shapes 4 determined 3 nodes 622 realizations 21 orbits 10
Coordinate list SHA256 145d7254f4f0633f633d9746c82ce334e741c0b90a6d5eb8f40714fa12ac56a5
END 10 cases 464 blocks 156 explicit colourings 5145 extensions
~~~

## Check bridge4

[How far a smaller set would have to move from the cube](OUTSIDE.md)

~~~text
Common cover (275, 529, 666)
high 1 unfixed 0 cases 1
high 1 unfixed 3 cases 1
high 2 unfixed 0 cases 4
high 3 unfixed 0 cases 5
END 4 shapes 11 determined 10 nodes 7441 realizations 112 orbits 58
Coordinate list SHA256 3c4f49868db959560dc7e1f6bc621c3973bc97b3080650c53c9bce025223a9ed
END 58 cases 2486 blocks 1424 explicit colourings 29575 extensions
~~~

## Check bridge5

[How far a smaller set would have to move from the cube](OUTSIDE.md)

~~~text
high 3 unfixed 0 cases 24
high 4 unfixed 0 cases 21
END 5 shapes 73 determined 66 nodes 162438 realizations 1759 orbits 631
Coordinate list SHA256 6b403445ef7ea4efb8fd20f880c01c1adb928a96f6f7ba7bd2fea43f579257af
END 631 cases 40039 blocks 22787 explicit colourings 313284 extensions
~~~

## Check bridge6-last

[How far a smaller set would have to move from the cube](OUTSIDE.md)

~~~text
Common cover (275, 529, 666)
Coordinate list SHA256 964f7e25556683aedb10dbb1ca94be7e6203dea3e10fe34174854ae2527c6a5c
END 6423 cases 414728 blocks 241555 explicit colourings 3193139 extensions
~~~

## Check bridge7-last

[Seven arbitrary changes still leave a colouring](OUTSIDE7.md)

~~~text
Common cover (275, 529, 666)
Coordinate list SHA256 6b08295dc12995eab3ffcc59a190ca5981e7653a5ca35aca7c0bcee80290645c
END 55046 cases 3749892 blocks 2325503 explicit colourings 27203868 extensions
~~~

## Check budget-all

[Eleven bases do not suffice on 26 rays](BUDGET26.md)

~~~text
All 21 surviving arrangements matched once.
1 979785 words 305521 angular 136727 sign 0 frame 537537 branch
3 1055 words 436 angular 11 sign 0 frame 608 branch
12 10045785 words 1404743 angular 1201667 sign 0 frame 7439375 branch
13 2835147 words 571434 angular 301254 sign 0 frame 1962459 branch
14 2876716 words 813308 angular 302870 sign 0 frame 1760538 branch
17 1280839 words 447388 angular 97118 sign 0 frame 736333 branch
135 19616873 words 2497775 angular 2773684 sign 0 frame 14345414 branch
136 19435859 words 5226085 angular 1835604 sign 0 frame 12374170 branch
137 1167697 words 328027 angular 95777 sign 0 frame 743893 branch
138 17308 words 6460 angular 1666 sign 0 frame 9182 branch
139 767779 words 269106 angular 54965 sign 0 frame 443708 branch
140 622 words 286 angular 6 sign 0 frame 330 branch
141 148011 words 59849 angular 6628 sign 0 frame 81534 branch
142 3376492 words 1022297 angular 207530 sign 0 frame 2146665 branch
143 993872 words 408791 angular 57227 sign 0 frame 527854 branch
144 43299 words 25097 angular 2086 sign 0 frame 16116 branch
189 344611 words 121294 angular 26471 sign 0 frame 196846 branch
190 399 words 172 angular 0 sign 0 frame 227 branch
191 142 words 34 angular 0 sign 0 frame 108 branch
229 1 words 0 angular 0 sign 0 frame 1 branch
230 196 words 68 angular 0 sign 0 frame 128 branch
All 21 proofs verified. 63932488 words.
~~~

## Check budget-rebuilt

[Eleven bases do not suffice on 26 rays](BUDGET26.md)

~~~text
Rebuilt all 21 proofs identically before compression.
~~~

## Check can28

[What the order-28 data prove](ORDER28.md)

~~~text
Bases 19 isolated 0 count 730
Maximum incidence 2 count 12347
Maximum incidence 3 count 141600
Maximum incidence 4 count 44
END 153991 records, all uncolourable
~~~

## Check cap-new

[Using the sharp probability to exclude actual graphs](CAPS.md)

~~~text
Verified 39 rows with 262532 independent sets
Verified 1 rows with 19887 independent sets
~~~

## Check caps_alt

[Checking the three area bounds](AREAS.md)

~~~text
Hole <= 20836444 / 268435456, directed loss <= 1411694 / 268435456
Both independent area checks passed.
~~~

## Check chart2

[Checking the three area bounds](AREAS.md)

~~~text
128 tested 4379 open 2891 worst 177533 / 33554432 at 127 127
256 tested 11489 open 5168 worst 168030 / 33554432 at 255 255
512 tested 20590 open 6542 worst 163635 / 33554432 at 252 330
1024 tested 26103 open 0 worst 161799 / 33554432 at 502 657
Second chart passed.
~~~

## Check compass-geometry

[Six bases away from a private ray’s perpendicular plane](AZIMUTH.md)

~~~text
37187 cases checked with 37187 interval leaves
All geometric exclusions verified {'I': 37187}
All clauses and leaves for 37187 rows checked
~~~

## Check contact

[Checking the three area bounds](AREAS.md)

~~~text
level  8 tested 2645 remaining 1291 max 173413 / 33554432 box 105 105
level  9 tested 5089 remaining 2460 max 166614 / 33554432 box 211 211
level 10 tested 9752 remaining 3606 max 163428 / 33554432 box 239 299
level 11 tested 14346 remaining 0 max 162182 / 33554432 box 478 599
All contact angles covered.
~~~

## Check contexts

[A forbidden mark needs nine other bases](NINE.md)

~~~text
A 3 48 95 32 0
B 8 346 2259 1589 21 0
C 37 163 14 0
D 63 1340 841 2 0
~~~

## Check cores_both

[How many rays can keep every basis tied to the others?](CORE.md)

~~~text
checked 5000
through25 8370 [((15, 'P'), 1), ((18, 'P'), 1), ((18, 'S'), 1), ((19, 'P'), 1), ((20, 'P'), 1), ((21, 'P'), 9), ((21, 'S'), 3), ((22, 'P'), 28), ((23, 'P'), 151), ((24, 'P'), 990), ((24, 'S'), 35), ((25, 'P'), 7137), ((25, 'S'), 11), ((25, 'X'), 1)]
checked 5000
checked 10000
checked 15000
checked 20000
checked 25000
checked 30000
checked 35000
checked 40000
checked 45000
checked 50000
n26 52588 [((26, 'P'), 52586), ((26, 'S'), 2)]
~~~

## Check count28

[Counting possible families of bases](CENSUS.md) · [What the order-28 data prove](ORDER28.md)

~~~text
16 119 6=3 7=36 8=64 9=15 10=1
17 310 6=1 7=17 8=145 9=120 10=24 11=3
18 650 6=1 7=7 8=97 9=299 10=210 11=32 12=4
19 1905 7=3 8=43 9=443 10=835 11=491 12=84 13=6
20 5423 7=1 8=18 9=264 10=1380 11=2372 12=1221 13=166 14=1
21 19620 7=1 8=7 9=117 10=1446 11=5426 12=8306 13=3876 14=437 15=4
22 76192 8=3 9=45 10=782 11=6374 12=22736 13=31894 14=13446 15=908 16=4
23 347189 8=1 9=18 10=321 11=5010 12=33540 13=110721 14=141624 15=53076 16=2861 17=17
24 1748733 8=1 9=7 10=124 11=2424 12=29515 13=191430 14=592847 15=695724 16=225866 17=10756 18=39
25 9897405 9=3 10=46 11=945 12=18337 13=199433 14=1227675 15=3521818 16=3788002 17=1091399 18=49611 19=134 20=2
26 61790826 9=1 10=18 11=341 12=7962 13=137353 14=1466188 15=8575252 16=22850752 17=22551687 18=5952625 19=248066 20=581
27 425593323 9=1 10=7 11=126 12=2904 13=70300 14=1151801 15=11854422 16=65141446 17=161521689 18=147640188 19=36732218 20=1474036 21=4185
28 3213724883 10=3 11=46 12=1007 13=27473 14=644561 15=10473967 16=103416255 17=533977666 18=1238562334 19=1062917208 20=253438580 21=10229783 22=35992 23=8
~~~

## Check cubes25b11

[An independent exclusion through 25 rays](LOWER.md)

~~~text
n25b11 verified trace 945 roots 100604 words 147 deferred 0 other graphs
END trace and archived verification receipts for 147 deferred cases agree. No open leaves.
~~~

## Check dense26

[Order 26 with at least thirteen bases](DENSE.md)

~~~text
Layer 13 {'roots': 137353, 'nodes': 4606254668, 'obligations': 0} geometry {}
Layer 19 {'roots': 248066, 'nodes': 248066, 'obligations': 0} geometry {}
Layer 20 {'roots': 581, 'nodes': 581, 'obligations': 0} geometry {}
Order 26, at least 13 bases {'roots': 61782504, 'nodes': 6256004709, 'obligations': 123}
~~~

The [262-part table](cert/dense26.txt) gives counts for the entire calculation. The two geometric columns distinguish 119 product proofs and four sign proofs.

## Check modulo three

The [modular check](MOD3.md) verifies four encodings of a single 28-vertex graph with 60 edges and 20 bases. Removing each of the twenty basis equations restores modular consistency. The 27-ray and 31-ray real controls both have modular solutions.

## Check eleven

[Which eleven bases could still work?](ELEVEN.md)

~~~text
26 arrangements 223 excluded 202 remaining by maximum multiplicity {2: 21}
27 arrangements 90 excluded 69 remaining by maximum multiplicity {2: 21}
28 arrangements 35 excluded 15 remaining by maximum multiplicity {2: 14, 3: 6}
29 arrangements 15 excluded 2 remaining by maximum multiplicity {2: 7, 3: 6}
30 arrangements 6 excluded 0 remaining by maximum multiplicity {2: 4, 3: 2}
All listed exclusions use integer bounds.
~~~

## Check elevencheck

[Which eleven bases could still work?](ELEVEN.md)

~~~text
Independent cosine comparisons passed, including both ends of all tangents.
All prices checked by inverse cosine intervals.
26 labelled graphs with labels grouped by multiplicity 76465 surviving by multiplicity and number of isolated bases [(2, 2, 9975), (2, 3, 25200), (2, 4, 10440)]
27 labelled graphs with labels grouped by multiplicity 5462 surviving by multiplicity and number of isolated bases [(2, 2, 420), (2, 3, 1690), (2, 4, 2082), (2, 5, 420)]
28 labelled graphs with labels grouped by multiplicity 492 surviving by multiplicity and number of isolated bases [(2, 1, 1), (2, 2, 10), (2, 3, 55), (2, 4, 160), (2, 5, 195), (2, 6, 12), (3, 4, 7), (3, 5, 15)]
29 labelled graphs with labels grouped by multiplicity 60 surviving by multiplicity and number of isolated bases [(2, 3, 1), (2, 4, 6), (2, 5, 19), (2, 6, 24), (3, 4, 1), (3, 5, 3), (3, 6, 4)]
30 labelled graphs with labels grouped by multiplicity 10 surviving by multiplicity and number of isolated bases [(2, 5, 1), (2, 6, 3), (2, 7, 4), (3, 6, 1), (3, 7, 1)]
~~~

## Check fan

[A shared ray can lose only once](FAN.md)

~~~text
3 double rays, need at least 32 effective pairs, preceding bound 997920153 / 10^9
4 double rays, need at least 32 effective pairs, preceding bound 999827066 / 10^9
5 double rays, need at least 32 effective pairs, preceding bound 999827066 / 10^9
6 double rays, need at least 32 effective pairs, preceding bound 999827066 / 10^9
7 double rays, need at least 32 effective pairs, preceding bound 999827066 / 10^9
~~~

## Check fancheck

[A shared ray can lose only once](FAN.md)

~~~text
Independent cosine comparisons passed, including both ends of all tangents.
~~~

## Check filtered-full

[What the order-28 data prove](ORDER28.md)

~~~text
Independent cycles after removing triangle boundaries {3: 2, 4: 11, 5: 34, 6: 13}
order 25  20 patterns: 4014401, 60 patterns: 3733419
order 28, 256 partitions, 95327 subtrees, 3700594377 connected records through this order
partition digest 9333389edf4b7930309dbdd46a15baf59e996d39bb971893d7eafc0bdee2f8fc
order 28, bases 10 unfiltered 3 filtered 3
order 28, bases 11 unfiltered 46 filtered 46
order 28, bases 12 unfiltered 1007 filtered 1007
order 28, bases 13 unfiltered 27473 filtered 27468
order 28, bases 14 unfiltered 644561 filtered 643198
order 26, 48 partitions, 3284 subtrees, 25914311 connected records through this order
partition digest b05a570fb9741acb44ca14ac87fa2c43d6223ec23de0aa84274d5cd58cc15bb2
order 26, 20 patterns 21092893
order 28, 512 partitions, 91590 subtrees, 781289247 connected records through this order
partition digest 094c02f69e4b2bd28532a35e6df6b78e004197419cea3d97fd496b8d0629a041
order 26 60 patterns 19225697
order 27 60 patterns 107744218
order 28 60 patterns 654621513
order 28 filtered rows [3, 46, 1007, 27468, 643198, 10217723, 88006493, 291556837, 235674880, 28493858]
All ten order-28 tallies reproduced.
~~~

## Check filtered-small

[What the order-28 data prove](ORDER28.md)

~~~text
order 28, bases 13 unfiltered 27473 filtered 27468
order 28, bases 14 unfiltered 644561 filtered 643198
order 26, 48 partitions, 3284 subtrees, 25914311 connected records through this order
partition digest b05a570fb9741acb44ca14ac87fa2c43d6223ec23de0aa84274d5cd58cc15bb2
order 26, 20 patterns 21092893
~~~

## Check floating-check

[Seven arbitrary changes still leave a colouring](OUTSIDE7.md)

~~~text
5 2 graphs, labelled boundary tests {'all': 1, 'marked': 1}
6 4 graphs, labelled boundary tests {'pairs': 3, 'marked': 68, 'all': 4}
7 10 graphs, labelled boundary tests {'marked': 111, 'all': 20, 'pairs': 13}
~~~

## Check forced19

[A graph that fails on both sides of one ratio](CORNER.md)

~~~text
Final dot product 310 terms. Negative discriminant polynomial 717 terms.
Ratio chart 1 positive coefficients 958 constant 4
Ratio chart -1 positive coefficients 1498 constant 4
Graph 3438 order 16 chart verified
Graph 3439 order 18 chart verified
Graph 3440 order 17 chart verified
3436 cases checked with 3436 interval leaves
Rows with or without forbidden marks {('g6', 'with'): 3388, ('g6', 'without'): 48, ('four', 'without'): 4}
All 3440 stored graphs excluded independently of their original certificates.
~~~

## Check fourcheck

[The exact angle for four forced steps](FOUR.md)

~~~text
Both divisions exact. All 56 positive Bernstein tests and five quartic bounds passed.
Independent check of 14 rays, all 91 pairs, all 364 triples, 16384 assignments and the four steps passed.
~~~

## Check freedom

[How many independent numbers can a smaller example need?](FREEDOM.md)

~~~text
Lower at 26 from T=11 to 16 55 52 46 47 49 50
Lower at 27 from T=11 to 16 57 54 50 48 50 51
Lower at 28 from T=11 to 16 59 56 53 49 51 52
Lower at 29 from T=11 to 16 61 58 55 50 52 53
Lower at 30 from T=11 to 16 62 60 57 53 53 54
~~~

## Check freedomcheck

[How many independent numbers can a smaller example need?](FREEDOM.md)

~~~text
Full block ceilings for sizes 3 to 15 4 6 9 11 14 17 19 22 25 28 32 35 39
At least 12 parameters, edge ceilings [27, 29, 32, 35, 37, 40, 43, 45, 48, 51]
At least 11 parameters, edge ceilings [29, 31, 34, 37, 39, 42, 45, 49, 52, 56]
At least 10 parameters, edge ceilings [23, 25, 28, 31, 33, 36, 39, 41, 44, 47, 51, 54, 58]
At least 9 parameters, edge ceilings [25, 27, 30, 33, 35, 38, 41, 45, 48, 52, 56, 60, 64]
Only the two partitions discussed in Section 5 remain.
~~~

## Check full20

[At twenty rays the obstruction has just one shape](TWENTY.md)

~~~text
20 distinct rays, 38 perpendicular pairs, 11 bases, mark 19 impossible. One solution [0, 5, 8, 11, 13, 16]
Deleting any other ray permits marking 19.
Witness masks 76065 598180 598540 598177 600097 598180 544961 544929 600097 600097 544961 544961 598177 598177 544929 536737 544929 536737 541260 536737
Exactly 21 colourings. Only ray 19 is always unmarked. No ray is always marked.
Forced parameters a^2=c^2=sqrt(2)-1, b=1+a^2 after reflections. All 20 rays determined.
Fresh trace END 1905 roots 41180598 words 11218972 sign 3138209 angle 0 deletion 2511 exposed
452 cases checked with 458 interval leaves
Checked 2511 exposed rows {'P': 2058, 'I': 452, 'iso': 1}
Surviving row 2485 root 1678 maps to witness by [19, 2, 0, 1, 11, 12, 3, 4, 7, 9, 8, 5, 6, 10, 13, 14, 15, 16, 18, 17]
SHA256 (trace, roots, output, certificates) 53228685d2b7d54da8fd9267e50996741cdb181db9b52b35f132381b16d32d22 3a106e55ce6db3f7e3309ffc0f632730aafc75f5fe74a2382f1cf48decc4ea3c 97e1137bdf8646ba6e4c85424a14914c7418cd0bbf8f54978a855a853aca021b 6345737bd362d5dcd127f91106eac0586ecba0edb0d1488f1aa80ad47624155a
~~~

## Check fullseven

[A forbidden mark needs eight other bases](SEVEN.md)

~~~text
19 2576101 words, 0 graphs, 0 need further proof
20 672793 words, 0 graphs, 0 need further proof
Checked profiles {'roots': 20, 'words': 22575127, 'sign': 1151707, 'exposed': 114441, 'angle': 6605309, 'remaining': 2832, 'I': 2832, 'leaves': 11729}
All seven-basis profiles closed.
~~~

## Check fulltie

[The price of forbidding two linked pairs](TIED.md)

~~~text
Verified all 188 twenty-ray rows by individual product identities.
SHA256  6351e131a0e997f268b76fd7a16275f9369fb0706eee034bef7fa082c9577ebd
SHA256  9f42d18e41e800eef0e0a1c2cbddf247af9f12bb0a206f91b69cc3cad69da8dd
SHA256  00756150e4b6c67046d9e88294a5e2cf1b69775d8707a5ab5bb399b9b8ee0101
All thresholds and the equality case verified.
~~~

## Check gapcheck

[Every plane must miss at least five bases below 31 rays](EQUATOR.md)

~~~text
012 initial 314 active 292
Closed 454 boxes, maximum depth 17, unresolved 0
021 initial 314 active 292
Closed 233 boxes, maximum depth 16, unresolved 0
102 initial 314 active 292
Closed 389 boxes, maximum depth 17, unresolved 0
120 initial 314 active 292
Closed 100 boxes, maximum depth 12, unresolved 0
201 initial 314 active 292
Closed 251 boxes, maximum depth 15, unresolved 0
210 initial 314 active 292
Closed 135 boxes, maximum depth 13, unresolved 0
END 1562 boxes. All six orders and 382 budgets verified.
~~~

## Check height3

[When the answer is exactly 31](FIVE.md)

~~~text
Height 3 145 directions 97 eligible 282 orthogonal pairs 50 bases 61 markings 2904 variables 7612 clauses
Verified 8204 steps by reverse unit propagation to the empty clause.
~~~

## Check history-latest

[How much of the lower bound has been checked?](AUDIT.md) · [Two mistaken exclusions in the historical graph library](CORRECTIONS.md)

~~~text
row 622 14 distinct real rays, 23 edges, 3 triples, colourable
row 713 14 distinct real rays, 23 edges, 4 triples, colourable
622 archived predicates satisfied, 68 nonzero cross products and two zero dot products
713 archived predicates satisfied, 68 nonzero cross products and two zero dot products
Five obstruction proofs and four supplementary graphs checked
Historical graphs 12339 by order {17: 1, 18: 2, 19: 19, 20: 441, 21: 11876}
Verified injections of valid records {1: 12263, 2: 58, 4: 1, 5: 14, 9: 3}
Additionally contain disputed records (lower bounds) {713: 3435, 622: 7}
Order 27 candidate 40 contains disputed record 713
Order 27 candidate 363 contains disputed record 713
~~~

## Check isolation

[Twelve bases on 26 rays can have at most two isolated bases in a counterexample](ISOLATED.md)

~~~text
Auditing earlier individual replays and their tree digests.
Roots with at least 0 through 5 isolated bases [7962, 5010, 1380, 120, 1, 0]
Directory {'words': 4664853, 'signs': 864892, 'frames': 3506, 'geometry': 0} deferred 1482 selected 78
Selected continuations 78 {'words': 419099710, 'signs': 73891650, 'frames': 0, 'geometry': 0}
All 120 roots with at least three isolated bases are excluded.
No conclusion from this proof on the other 1404 deferred roots.
~~~

## Check leafcheck

[How far two marked rays can force a contradiction](ANGLES.md)

~~~text
Four steps verified, 12210 cells
Five steps verified, 144000 cells
~~~

## Check ledger

[Auditing other searches](REPLAY.md)

~~~text
order 24 checked 605 checkpoint files
order 25 checked 5183 checkpoint files
checked occurrences Counter({(25, 'phase'): 975, (25, 'log'): 3, (24, 'phase'): 2}) unique labelled Counter({(25, 'phase'): 967, (25, 'log'): 3, (24, 'phase'): 2})
checked 5000 jobs Counter({'phase': 2874})
checked 10000 jobs Counter({'phase': 7005})
checked 15000 jobs Counter({'phase': 8557})
checked 20000 jobs Counter({'phase': 20363})
checked 25000 jobs Counter({'phase': 24851})
checked 29367 jobs across 50603428 input rows and 25114 outputs Counter({'phase': 24991, 'log': 114, 'rank': 9})
The logs cover the listed ranges. Internal pruning and the input list need separate justification.
~~~

## Check left6-fresh

[Seven arbitrary changes still leave a colouring](OUTSIDE7.md)

~~~text
END 52 sets 20561 blocks 28215 colourings 2210 peak
END 52 sets 20647 blocks 28715 colourings 2841 peak
END 52 sets 19053 blocks 27198 colourings 2649 peak
END 52 sets 19917 blocks 28686 colourings 2392 peak
At most one forced mark through 27 in each three-ray case.
~~~

## Check left6a

[How far a smaller set would have to move from the cube](OUTSIDE.md)

~~~text
END 79 sets 27099 blocks 41527 colourings 2801 peak
Small blocks {('yes', 24): 14, ('yes', 23): 2, ('yes', 22): 1, ('hit', 24): 5, ('hit', 23): 1}
Fixed zeros 132 simultaneous perpendicular pairs 0 outside normals []
Unavoidable pair records 84
Disjoint unavoidable pairs 12 [((27, 29), (9, 45), 61573443481213), ((29, 36), (23, 45), 37868319662109), ((31, 38), (27, 43), 10380658851869)]
No two-by-two family of unavoidable pairs and no new normal with two fixed zeros.
~~~

## Check left6b

[How far a smaller set would have to move from the cube](OUTSIDE.md)

~~~text
END 52 sets 20561 blocks 28215 colourings 2210 peak
END 52 sets 20647 blocks 28715 colourings 2841 peak
END 52 sets 19053 blocks 27198 colourings 2649 peak
END 52 sets 19917 blocks 28686 colourings 2392 peak
At most one forced mark through 27 in each three-ray case.
~~~

## Check left7a

[Seven arbitrary changes still leave a colouring](OUTSIDE7.md)

~~~text
END 77 sets 26077 blocks 39904 colourings 2801 peak
36 zero records 12 pair records 12 compatible pairs of records
Through 23 there is at most one of each, and if both occur the normal is the fixed zero.
~~~

## Check left7b

[Seven arbitrary changes still leave a colouring](OUTSIDE7.md)

~~~text
high 1 unfixed 0 cases 1
high 1 unfixed 3 cases 1
high 2 unfixed 0 cases 4
high 3 unfixed 0 cases 5
high 4 unfixed 0 cases 4
END 4 shapes 15 determined 14 nodes 8338 realizations 210 orbits 75
Position SHA256 052ab98c8b549969810fcfd95b46a48c3b56bccbff0e0485888dd7b6c0b0b9e3
END 75 sets 197486 blocks 608098 lists 13260 peak
At most one forced mark through 27 with all four new positions retained.
~~~

## Check lens

[The largest two-neighbour probability](SHARES.md)

~~~text
Spherical triangle area divided by 2π is between 0.022377969477135 and 0.022377969477136.
One-neighbour probability is between 0.050714289123842 and 0.050714289123843.
~~~

## Check lower25

[An independent exclusion through 25 rays](LOWER.md)

~~~text
25-t13 199433 roots 101447965 steps 0 obligations checked {}
25-t14 1227675 roots 37201561 steps 0 obligations checked {}
25-dense 8450966 roots 16911500 steps 2 obligations checked {'P': 2}
All T>=11 for n 17 checked 3
All T>=11 for n 18 checked 36
All T>=11 for n 19 checked 581
All T>=11 for n 20 checked 3760
All T>=11 for n 21 checked 18049
All T>=11 for n 22 checked 75362
All T>=11 for n 23 checked 346849
All T>=11 for n 24 checked 1748601
All T>=11 for n 25 checked 9897356
Verified replays through 25 {'roots': 12090597, 'nodes': 434715950, 'obligations': 2, 'sat': 147}
~~~

## Check mass25

[Counting possible families of bases](CENSUS.md)

~~~text
passed 1035 mass equalities, 11981989 connected structures, 49606 collision comparisons
~~~

## Check mirror-poly

[The nine mirror planes have minimum 31](MIRRORS.md)

~~~text
words 13120 [((2, 'neg'), 22), ((3, 'neg'), 30), ((3, 'rational'), 6), ((4, 'neg'), 170), ((4, 'quadratic'), 34), ((4, 'rational'), 18), ((5, 'constant'), 2), ((5, 'neg'), 414), ((5, 'quadratic'), 108), ((5, 'rational'), 116), ((6, 'neg'), 1648), ((6, 'quadratic'), 792), ((6, 'rational'), 324), ((7, 'constant'), 28), ((7, 'neg'), 4770), ((7, 'quadratic'), 2908), ((7, 'rational'), 1730)] forms 1001
0 Counter({'paths': 44, ('one', 7): 6, ('one', 5): 2}) 3.4
200 Counter({'paths': 2516, ('one', 7): 516, ('one', 6): 172, ('one', 5): 16, ('one', 4): 6}) 6.5
400 Counter({'paths': 5788, ('one', 7): 1106, ('one', 6): 308, ('one', 5): 48, ('one', 4): 12, ('one', 3): 2}) 10.2
600 Counter({'paths': 9380, ('one', 7): 1854, ('one', 6): 434, ('one', 5): 88, ('one', 4): 18, ('one', 3): 4}) 16.2
800 Counter({'paths': 12112, ('one', 7): 2444, ('one', 6): 562, ('one', 5): 120, ('one', 4): 26, ('one', 3): 4}) 20.5
1000 Counter({'paths': 16722, ('one', 7): 3186, ('one', 6): 772, ('one', 5): 164, ('one', 4): 38, ('one', 3): 6}) 27.1
Complete Counter({'paths': 16722, ('one', 7): 3186, ('one', 6): 772, ('one', 5): 164, ('one', 4): 38, ('one', 3): 6})
~~~

## Check mirror-radical

[The nine mirror planes have minimum 31](MIRRORS.md)

~~~text
Seven pairs, both real roots Counter({'closures': 60664, 'words': 13120, 'quadratic': 6604, ('chains', 7): 5682, ('chains', 6): 1436, ('chains', 5): 272, ('chains', 4): 72, ('chains', 3): 6})
~~~

## Check mirrors

[The nine mirror planes have minimum 31](MIRRORS.md)

~~~text
Triples 3 residual unions 6 Counter({30: 6})
Triples 4 orbits 1 lists agree 2976
Triples 4 residual unions 0 Counter()
Residual unions Counter({30: 169, 29: 56, 28: 25, 27: 10}) new pairs 6 size-30 extensions 76041
Nine planes verified through 30.
~~~

## Check never19

[Exactly 20 rays are needed to forbid a mark](NEVER.md)

~~~text
20 distinct rays, 38 perpendicular pairs, 11 bases, mark 19 impossible. One solution [0, 5, 8, 11, 13, 16]
Deleting any other ray permits marking 19.
Witness masks 76065 598180 598540 598177 600097 598180 544961 544929 600097 600097 544961 544961 598177 598177 544929 536737 544929 536737 541260 536737
END 1211 roots 5462798 words 1293416 sign 381633 angle 0 deletion 50 exposed
Checked all exposed rows: {'P': 49, 'X': 1}
SHA256 (rows, trace, roots, certificates) 13e18fdba6683db7563fc18743ba60ac33d92b5f16fb605e564df76a6cced149 5a090535b5fbcc2dfdb2285330574c83cbb523d5aade51592f9fb5f554998769 8e8f5e6fe39159ecb898914b7ee95b3d28428f7d0835c401e2005efbe13a2c89 a251c18d5e238cc43213100bdfd2f371cb3ec99ef40ebd7d1fc3bb2f46ff4ea0
~~~

## Check octic

[Two paths give a bound of eight on the field degree](TWO.md)

~~~text
Sign change on (7/5,3/2), no monic divisor among 16104 modulo 11.
Nine distinct rays, eleven edges, two exceptional coordinate triples.
The direct edge and a path of length four give independent equations.
~~~

## Check one-geometry

[A permanently marked ray needs at least 23 rays](ONE.md)

~~~text
25 rays in H, 54 pairs, 14 bases. All eight colourings mark (0,0,1).
All 18 rows excluded by products. SHA256 f7f4d1feef6f983cb6dbfcdd0e6fbea0cf28daafec4898d377539d25e5b7fa01 42eac3c7c8b22a335eaa208d56fdc7c57d752a40e7e109e5fdc1b6d0c5302585
~~~

## Check order28

[What the order-28 data prove](ORDER28.md)

~~~text
path 10000 {'XOR': 9998, 'P': 2}
path 20000 {'XOR': 19998, 'P': 2}
path 30000 {'XOR': 29991, 'P': 9}
path 40000 {'XOR': 39685, 'P': 293, 'S': 22}
path 50000 {'XOR': 49685, 'P': 293, 'S': 22}
path 60000 {'XOR': 59681, 'P': 297, 'S': 22}
path 70000 {'XOR': 69681, 'P': 297, 'S': 22}
path 80000 {'XOR': 79675, 'P': 303, 'S': 22}
path 90000 {'XOR': 89472, 'P': 506, 'S': 22}
path 100000 {'XOR': 99460, 'P': 518, 'S': 22}
path 110000 {'XOR': 109446, 'P': 530, 'S': 24}
path 120000 {'XOR': 119419, 'P': 557, 'S': 24}
path 130000 {'XOR': 129410, 'P': 566, 'S': 24}
path 140000 {'XOR': 139122, 'P': 849, 'S': 29}
path 150000 {'XOR': 148223, 'P': 1710, 'S': 67}
END 153991 geometric exclusion proofs verified {'XOR': 152200, 'P': 1723, 'S': 68}
~~~

## Check outer-force7

[Seven arbitrary changes still leave a colouring](OUTSIDE7.md)

~~~text
END 55 sets 21781 blocks 30506 colourings 2147 peak
First forced mark 62057566817821 solutions 8 fixed zeros 8 disjoint pair tests 31878
Potential small blockers by marked ray with the extra pair [(0, 62057566817821), (3, 47622865805341), (20, 2948328191)]
No two old marks forced through 27 rays with that extra pair.
~~~

## Check outer5-verified

[How far a smaller set would have to move from the cube](OUTSIDE.md)

~~~text
high 0 unfixed 5 cases 3
high 1 unfixed 0 cases 5
high 1 unfixed 3 cases 1
high 2 unfixed 0 cases 16
high 2 unfixed 3 cases 3
high 3 unfixed 0 cases 24
high 4 unfixed 0 cases 21
END 5 shapes 73 determined 66 nodes 162438 realizations 1759 orbits 631
~~~

## Check outer6

[How far a smaller set would have to move from the cube](OUTSIDE.md)

~~~text
high 3 unfixed 0 cases 111
high 3 unfixed 3 cases 9
high 4 unfixed 0 cases 120
high 5 unfixed 0 cases 70
END 6 shapes 422 determined 383 nodes 6322651 realizations 21309 orbits 6423
~~~

## Check outer7wide

[Seven arbitrary changes still leave a colouring](OUTSIDE7.md)

~~~text
END 7 shapes 3219 determined 2990 nodes 119869774 realizations 185714 orbits 55046
~~~

## Check outercheck

[How far a smaller set would have to move from the cube](OUTSIDE.md)

~~~text
high 3 unfixed 0 cases 24
high 4 unfixed 0 cases 21
END 5 shapes 73 determined 66 nodes 162438 realizations 1759 orbits 631
END 631 sets 218886 blocks 381117 colourings 3061 peak
All 631 determined patterns checked on 5 additional rays.
~~~

## Check overlap-final

[How a forbidden mark can be shared](OVERLAP.md)

~~~text
Union 30 rays 17 bases 63 edges 43 markings on basis rays
All one-ray completions colourable 12
Matched rays 10 [(0, 2), (1, 1), (2, 0), (5, 6), (6, 5), (7, 14), (9, 13), (10, 15), (11, 4), (12, 3)]
Union 30 rays 17 bases 63 edges 43 markings on basis rays
One colouring [0, 5, 8, 11, 13, 16, 21, 22, 26]
All one-ray completions colourable 12
Verified placements by union size {30: 2}
~~~

## Check parameters

[Six bases away from a private ray’s perpendicular plane](AZIMUTH.md)

~~~text
0 0 174 partitions 14 plans 89610 layouts
1 0 174 partitions 43 plans 398982 layouts
2 0 112 partitions 125 plans 1112272 layouts
3 0 64 partitions 293 plans 1127360 layouts
4 0 37 partitions 686 plans 1147555 layouts
5 0 22 partitions 1514 plans 1098702 layouts
5 1 22 partitions 871 plans 884422 layouts
Total 5858903 canonical input SHA256 fec70a4cde676d3d6d52fdd149669367d8928ff88db180b2958cb3c4e2597473
~~~

## Check plan60

[What the order-28 data prove](ORDER28.md)

~~~text
Compared 4260 graphs to their seven source files
Checked input rows 60 and 434 traversal orders
Pattern sources {'libstarstar.txt': 54, 'unemb.txt': 1, 'libE.txt': 5} geometry {'P': 53, 'S': 4, 'X': 3}
Ordered pattern-file digest 434d675f56ee47c2a49b87d8e6f85caa5f6e7d6ae2bfa0876c4017fca6a4ed90
~~~

## Check pole-check

[Four bases beyond a plane](POLE.md)

~~~text
Candidate equations 249 initially active 156
Verified all parameter boxes {'cuts': 25, 'one side needs six': 24, 'max depth': 8, 'per-plane sum': 2}
~~~

## Check pole-recompute

[Four bases beyond a plane](POLE.md)

~~~text
Independent angle cover {'no pair': 20, 'incompatible': 2}
~~~

## Check pxfinal

[Every plane must miss at least five bases below 31 rays](EQUATOR.md)

~~~text
Case 1   roots 126 split 160 closed 161 unresolved 0
Case 2   roots 104 split 60 closed 61 unresolved 0
Case 3   roots 126 split 145 closed 146 unresolved 0
Case 4   roots 95 split 23 closed 24 unresolved 0
Case 5   roots 104 split 67 closed 68 unresolved 0
Case 6   roots 95 split 23 closed 24 unresolved 0
~~~

## Check quadratic

[A smaller system of quadratic equations for the coordinates](QUADRATIC.md)

~~~text
Verified 2119 chart estimates and 748 degree counts. Largest angular multiplier 64
Conway–Kochen 17 frames {'equations': 7242, 'charts': 102, 'double slopes': 116, 'horizontal savings': 256}
Variables across the tested charts 13 through 26
~~~

## Check read20

[At twenty rays the obstruction has just one shape](TWENTY.md)

~~~text
Basis inventory 43259e2ecf34ae0783e7322006299065f1f4c8c6b3c25c00bd8b509b3484993b
20 after 1905 roots 1905 checked 41180598 words 3138209 angle 0 deletion 2511 exposed 2377 seconds
END 1905 roots 41180598 words 11218972 sign 3138209 angle 0 deletion 2511 exposed
~~~

## Check regression

[Reproduce the calculations](RUN.md)

~~~text
Independent exact cover found no marking and coloured all 31 deletions.
Rejected 16 damaged inputs.
zero vector, antipodal duplicate, rounded coordinate, bogus basis, failed deletion, missing branch, missing partition, duplicated partition, mixed ordering, zero coefficient, missing path edge, missing conflict, no empty clause, non-unit hint, adjacent marks, uncovered hole
~~~

## Check rings

[How much of the lower bound has been checked?](AUDIT.md)

~~~text
25 31 proofs, without a ring 12 with rings 19
26 1067 proofs, without a ring 351 with rings 716
27 524 proofs, without a ring 111 with rings 413
No colouring. Doubled pentagon sums {4: 54, 2: 1} failed four-ray tests 23 (23, 0, 15, 13)
Second graph has no three-colouring but admits marks [0, 6, 8, 10, 17, 18, 20, 25, 27]
~~~

## Check rr20-5

[The price of forbidding two linked pairs](TIED.md)

~~~text
Basis inventory 43259e2ecf34ae0783e7322006299065f1f4c8c6b3c25c00bd8b509b3484993b
Passed 20 cap 5 roots 5423 choices 162474 words 68973919 signs 14885284 forced 2905672 markings 35895313 degree 5313728 ordering 9973734 remaining 188
~~~

## Check seedread2

[Exactly 20 rays are needed to forbid a mark](NEVER.md)

~~~text
Basis inventory 43259e2ecf34ae0783e7322006299065f1f4c8c6b3c25c00bd8b509b3484993b
13 after 3 roots 3 checked 13 words 0 angle 0 deletion 0 exposed 0.0171804 seconds
14 after 25 roots 25 checked 193 words 0 angle 0 deletion 0 exposed 0.0175975 seconds
15 after 55 roots 55 checked 1308 words 0 angle 0 deletion 0 exposed 0.0190295 seconds
16 after 132 roots 132 checked 11379 words 82 angle 0 deletion 0 exposed 0.495658 seconds
17 after 251 roots 251 checked 75028 words 1388 angle 0 deletion 0 exposed 3.28461 seconds
18 after 561 roots 561 checked 515384 words 18884 angle 0 deletion 0 exposed 25.6922 seconds
19 after 1211 roots 1211 checked 5462798 words 381633 angle 0 deletion 50 exposed 306.713 seconds
END 1211 roots 5462798 words 1293416 sign 381633 angle 0 deletion 50 exposed
~~~

## Check seven

[A forbidden mark needs eight other bases](SEVEN.md)

~~~text
1 230213 words, 42 graphs, 0 need further proof
2 449618 words, 1687 graphs, 0 need further proof
3 479754 words, 67 graphs, 0 need further proof
4 185901 words, 0 graphs, 0 need further proof
5 380915 words, 1578 graphs, 0 need further proof
6 1146460 words, 7498 graphs, 3 need further proof
Verified additional proofs for profile 6 {'roots': 1, 'words': 1146460, 'sign': 110083, 'angle': 138076, 'exposed': 7498, 'remaining': 3, 'I': 3, 'leaves': 9}
7 1321061 words, 230 graphs, 0 need further proof
8 630772 words, 0 graphs, 0 need further proof
9 101657 words, 0 graphs, 0 need further proof
10 70603 words, 6 graphs, 0 need further proof
11 198284 words, 781 graphs, 0 need further proof
12 376847 words, 293 graphs, 0 need further proof
13 293441 words, 0 graphs, 0 need further proof
14 98327 words, 0 graphs, 0 need further proof
15 713014 words, 3071 graphs, 0 need further proof
16 2432866 words, 58887 graphs, 2311 need further proof
Verified additional proofs for profile 16 {'roots': 1, 'words': 2432866, 'sign': 81352, 'angle': 224768, 'exposed': 58887, 'remaining': 2311, 'I': 2311, 'leaves': 10100}
17 5003362 words, 39162 graphs, 518 need further proof
Verified additional proofs for profile 17 {'roots': 1, 'words': 5003362, 'sign': 171154, 'angle': 1448100, 'exposed': 39162, 'remaining': 518, 'I': 518, 'leaves': 1620}
18 5213138 words, 1139 graphs, 0 need further proof
19 2576101 words, 0 graphs, 0 need further proof
20 672793 words, 0 graphs, 0 need further proof
Checked profiles {'roots': 20, 'words': 22575127, 'sign': 1151707, 'exposed': 114441, 'angle': 6605309, 'remaining': 2832, 'I': 2832, 'leaves': 11729}
All seven-basis profiles closed.
~~~

## Check seven-patterns

[Seven arbitrary changes still leave a colouring](OUTSIDE7.md)

~~~text
6b08295dc12995eab3ffcc59a190ca5981e7653a5ca35aca7c0bcee80290645c
6b08295dc12995eab3ffcc59a190ca5981e7653a5ca35aca7c0bcee80290645c
Direct byte comparison passed for all 55046 lines (2934453 bytes).
~~~

## Check shares

[The largest two-neighbour probability](SHARES.md)

~~~text
s [760689853402283784802040416127219257214194, 760689853402283784802040416127219257214195] / 10^42
cap [292893218813452475599155637895150960715164, 292893218813452475599155637895150960715165] / 10^42
gap [121320343559642573202533086314547117854505, 121320343559642573202533086314547117854508] / 10^42
one [50714289123842476986962017467972241396490, 50714289123842476986962017467972241405829] / 10^42
two [22377969477135471250797736225093922018339, 22377969477135471250797736225093922019610] / 10^42
All inequalities verified with integers.
~~~

## Check shellhost

[How far a smaller set would have to move from the cube](OUTSIDE.md)

~~~text
Original 49 cross product pool 349 remaining 121 edges 402 bases 74 covers 99 clauses 10640
Passed 198202 reverse unit propagation steps up to 30 rays
~~~

## Check split2

[The sharp angle for one split with two forced steps per branch](SPLIT.md)

~~~text
Branch 2 can force a perpendicular pair among [2, 5, 8]
Branch 3 can force a perpendicular pair among [3, 11, 14]
Branch 4 can force a perpendicular pair among [4, 17, 20]
23 lines, 36 edges, 7 bases. Cosine lies strictly between 0.788260709 and 0.788260710.
~~~

## Check split_angle

[The sharp angle for one split with two forced steps per branch](SPLIT.md)

~~~text
seeds 0 0 marks [2, 5, 10, 11, 15, 17, 21]
seeds 0 1 marks [1, 3, 5, 9, 11, 16, 17, 21]
seeds 1 0 marks [0, 2, 5, 10, 11, 15, 17, 21]
seeds 1 1 marks None
23 rays, 36 edges, 7 bases
cosine times 10^16 strictly between 7882607097803700 and 7882607097803702
Verified
~~~

## Check starts

[Ten scalar choices suffice](STARTS.md)

~~~text
Unordered partitions 785 remaining 11
28 49 14 [14] (3, 3, 3, 3, 3) (10,)
29 50 14 [14] (3, 3, 3, 3, 11) (3,)
29 50 15 [14] (3, 3, 3, 3, 5) (9,)
29 51 15 [14] (3, 3, 3, 3, 4) (10,)
29 52 15 [14, 15] (3, 3, 3, 3, 3) (11,)
30 53 14 [14] (3, 3, 3, 3) (3, 3, 9)
30 53 15 [14, 15] (3, 3, 3, 3, 12) (3,)
30 53 16 [14, 15] (3, 3, 3, 4, 4) (10,)
30 54 16 [14, 15, 16] (3, 3, 3, 3, 4) (11,)
30 54 16 [14, 15, 16] (3, 3, 3, 3, 5) (10,)
30 56 17 [14, 15, 16, 17] (3, 3, 3, 3, 3) (12,)
~~~

## Check symcheck

[Auditing other searches](REPLAY.md)

~~~text
order26/candidates-sparse-part.g6 6 checked
symmetric/u.28.2.g6 4193 checked
symmetric/big30.g6 2798 checked
symmetric/open_all.g6 64 checked
7061 exclusions verified [((26, 'P'), 6), ((28, 'P'), 4195), ((28, 'S'), 9), ((30, 'P'), 2851)]
~~~

## Check syntax

[An independent exclusion through 25 rays](LOWER.md)

~~~text
147 files, 4168785 input clauses, 2870237 RUP steps, 109922242 reasons, 3382 permutations, 59 geometric clauses, 147 empty clauses. Syntax and ranges passed.
~~~

## Check tenzero

[How much of the lower bound has been checked?](AUDIT.md)

~~~text
26 real rays, 52 perpendicular pairs, 11 bases. The pole is forced to zero.
Six of the ten bases away from the pole meet its plane. A colouring is [3, 6, 9, 13, 15, 17, 21, 25]
Omit (1, 2, 3) then mark [0, 5, 7, 9, 13, 15, 18, 21, 23]
Omit (3, 4, 5) then mark [0, 1, 7, 9, 13, 15, 18, 22, 23]
Omit (6, 7, 8) then mark [0, 1, 4, 10, 14, 16, 19, 23]
Omit (9, 10, 11) then mark [0, 1, 4, 7, 13, 15, 18, 22, 23]
Omit (12, 13, 14) then mark [0, 1, 4, 7, 10, 15, 18, 22, 23]
Omit (12, 15, 16) then mark [0, 1, 4, 7, 10, 14, 19, 23]
Omit (17, 18, 19) then mark [0, 1, 4, 7, 10, 14, 15, 23]
Omit (15, 19, 20) then mark [0, 1, 5, 8, 10, 14, 16, 17, 24]
Omit (14, 21, 22) then mark [0, 1, 5, 7, 9, 13, 15, 18, 23]
Omit (23, 24, 25) then mark [0, 1, 5, 8, 9, 14, 15, 17]
~~~

## Check tie20-geometry

[The price of forbidding two linked pairs](TIED.md)

~~~text
17 rays 8 bases 32 pairs pole 16 forbidden (14, 13) (15, 12) squared cosine 1/5 marking masks [50217, 12551, 50217, 12551, 65803]
19 rays 9 bases 39 pairs pole 18 forbidden (1, 16) (7, 10) squared cosine 1/2 marking masks [251, 226816, 251, 226816, 294985]
23 rays 13 bases 47 pairs pole 4 forbidden (19, 21) (18, 20) squared cosine 16/25 marking masks [919047, 7350345, 919047, 7350345, 2587]
24 rays 13 bases 51 pairs pole 8 forbidden (19, 12) (9, 6) squared cosine 2/3 marking masks [3876352, 20731, 3876352, 20731, 8638]
All eight survivors match the rigid tie on 19 rays with its two specified pairs.
Verified all 188 twenty-ray rows by individual product identities.
~~~
