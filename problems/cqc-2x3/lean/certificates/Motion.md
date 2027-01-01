# A moving probe at address 1268

The final moving ticket in the reverse direction has path `1111101`. A zero takes the first half and a one the last half of the current interval. The fixed contact uses 108 terms. At the displaced point both recorded orders are 444. A single large reduction would retain the intermediate enclosures for both sums.

The generator [motion.py](motion.py) proposes seven transitions per sum. Six have length 64 and the last has length 60. With the grouping parameter set to two, the kernel checks four modules in each direction. The theorem in [MovingCheckpoint](CQC/MovingCheckpoint.lean) proves that each update preserves all the components needed by the original probe. [MovingKeys](CQC/MovingKeys.lean) checks equality component by component. The displacement is squared after shifting and every product keeps the original order of rounding. The conclusion is the original subtree of [ProbeSplit](CQC/ProbeSplit.lean).

To emit the standalone sources, generate the row inputs first with the existing preparation script. In the certificates directory, pass a prepared project containing `plans` and `CQC` as the first argument and a new directory as the second.

~~~sh
python3 -IB emit_motion.py "$prepared" "$output"
~~~

The command calls `motion.modules(1268, entry, '1111101', size=64, group=2)`. The batch adapter in [horizontal_split.py](horizontal_split.py) assigns the modules numbered filenames. It verifies that renaming imports leaves the proof body unchanged. The source generator alone does not certify the numerical result.

The physical verification session developed the two recurrence projections, the component equalities and their generator. The numerical verification session supplied the checked input header, the split into horizontal subtrees and the assembly with the original row decision.
