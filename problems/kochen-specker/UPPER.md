# A proof of the upper bound on one sheet

A ray is a line through the origin. Replacing a vector by any nonzero multiple leaves the ray unchanged. Marking a ray means giving it the value 1. Two perpendicular rays cannot both be marked, and a basis needs exactly one mark.

Here is a Conway–Kochen configuration. The numbers on the left name the rays. For example, 4 means the line through $(0,1,-1)$. Testing perpendicularity requires only integer arithmetic. Multiply matching coordinates and add. Zero means perpendicular.

| Ray | Vector | Ray | Vector | Ray | Vector |
|---:|:---|---:|:---|---:|:---|
|1|(0,0,1)|12|(1,1,−1)|23|(2,1,0)|
|2|(0,1,0)|13|(1,1,1)|24|(1,−2,−1)|
|3|(1,0,0)|14|(0,1,−2)|25|(1,−2,1)|
|4|(0,1,−1)|15|(0,1,2)|26|(1,−1,−2)|
|5|(0,1,1)|16|(0,2,−1)|27|(1,1,−2)|
|6|(1,−1,0)|17|(0,2,1)|28|(1,2,−1)|
|7|(1,0,−1)|18|(1,−2,0)|29|(1,2,1)|
|8|(1,0,1)|19|(1,0,−2)|30|(2,−1,1)|
|9|(1,1,0)|20|(1,2,0)|31|(2,1,1)|
|10|(1,−1,−1)|21|(2,−1,0)|||
|11|(1,−1,1)|22|(2,0,1)|||

The 17 bases are
```
(1,2,3)     (3,4,5)     (2,7,8)     (1,6,9)
(3,15,16)   (3,14,17)   (1,20,21)   (2,19,22)   (1,18,23)
(8,12,24)   (7,13,25)   (9,11,26)   (6,13,27)
(8,10,28)   (7,11,29)   (5,12,30)   (4,10,31)
```

There are also 20 perpendicular pairs outside those bases.
```
(9,10)  (5,11)  (6,12)  (4,13)
(14,24) (23,24) (15,25) (23,25) (16,26) (22,26) (17,27) (22,27)
(15,28) (21,28) (14,29) (21,29) (19,30) (20,30) (18,31) (19,31)
```

## Six cases

The [offline guide](guide/index.html) lets you open a case or see a colouring after any one deletion. Download the HTML file and open it locally. It uses no scripts or remote assets.

![The first choice splits three ways. Each second choice leaves just one forced path to an impossible basis.](guide/choices.svg)

One of 1, 2 and 3 must be marked. If it is 1 or 2, basis (3,4,5) forces a choice between 4 and 5. If it is 3, basis (1,6,9) forces a choice between 6 and 9. Each row of the table starts with one of those six choices.

Cross out every ray perpendicular to a marked ray. When two members of a basis are crossed out, mark the third. Each middle column lists the resulting marks in order. The final column is a basis with **all three** members crossed out.

| First two marks | Forced marks | Impossible basis |
|:---|:---|:---|
|1, 4|27, 14, 19, 12, 7, 28, 16|(9,11,26)|
|1, 5|26, 15, 19, 10, 7, 24, 17|(6,13,27)|
|2, 4|25, 16, 18, 28, 20, 12, 9, 29, 17|(6,13,27)|
|2, 5|24, 17, 18, 29, 20, 10, 6, 25, 16|(9,11,26)|
|3, 6|30, 21, 22, 11, 8, 25, 18|(4,10,31)|
|3, 9|31, 23, 22, 13, 8, 29, 20|(5,12,30)|

For the first row, 1 eliminates 6 and 4 eliminates 13. This forces 27 in (6,13,27). Now 27 eliminates 17 and 22, so 14 and 19 are forced. Ray 19 eliminates 30, and 4 eliminated 5, so 12 is forced. Ray 12 eliminates 8, forcing 7. Then 28 is forced, which eliminates 15 and forces 16. In the last basis, 1 eliminated 9, 7 eliminated 11, and 16 eliminated 26.

Thus 31 rays suffice. The [certificate](cert/upper.json) also contains a valid colouring after each possible single deletion. This shows that this particular set has no smaller uncolourable subset. A different configuration could still be smaller.
