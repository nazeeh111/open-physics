import CQC.TailApply
import CQC.TailChord
import CQC.TailCutoffs
import CQC.TailGibbs
import CQC.TailProfile
import CQC.TailScores
import CQC.TailTrace

/-! Empty and zero-mass groups, a repeated eigenvalue, and endpoint rates. -/
open CQC.Tail

example : mass ![(1:ℝ)/2,1/2,0,0,0,0] = 0 := by
  rw [mass_eq]
  · norm_num
  · norm_num [Fin.sum_univ_succ]

example (t : Fin 6 → ℝ) :
    (∑ i ∈ (∅ : Finset (Fin 6)), (term 0 + 0 * t i)) ≤
        term (∑ _i ∈ (∅ : Finset (Fin 6)), (0:ℝ)) +
        (∑ _i ∈ (∅ : Finset (Fin 6)), (0:ℝ)) * pressure ∅ t :=
  group_bound ∅ (p:=fun _ => 0) t (by simp)

example : 137/100 + binary 0 - charge 0 = 137/100 := by
  rw [binary_zero]
  norm_num [charge]

example : 137/100 + binary (1/25) - charge (1/25) < 3/2 :=
  at_four (by norm_num) le_rfl

example : 137/100 + binary (7/100) - charge (7/100) < 31/20 :=
  at_seven (by norm_num) le_rfl

example : fullCharge (2/3) = 32/125 - 2/3 := by
  norm_num [fullCharge,charge]

example : loss (-1) = loss 1 := by
  norm_num [loss,CQC.MomentLift.g]

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U V : OrthonormalBasis (Fin 6) ℂ E)
    {p t : Fin 6 → ℝ} (hp : Antitone p) (ht : Antitone t) :
    ∑ j, CQC.Entropy.born V U p j * t j ≤ ∑ i, p i * t i :=
  trace_bound U V hp ht

#print axioms CQC.Tail.Available
#print axioms CQC.Tail.deficit
#print axioms CQC.Tail.gap
#print axioms CQC.Tail.profile
#print axioms CQC.Tail.gap_deficit
#print axioms CQC.Tail.rank_two_entropy
#print axioms CQC.Tail.four_percent
#print axioms CQC.Tail.seven_percent
#print axioms CQC.Tail.fullCharge
#print axioms CQC.Tail.extrapolate
#print axioms CQC.Tail.rest_le
#print axioms CQC.Tail.all_masses
#print axioms CQC.Tail.loss
#print axioms CQC.Tail.spread
#print axioms CQC.Tail.chord
#print axioms CQC.Tail.score
#print axioms CQC.Tail.table_bound
#print axioms CQC.Tail.marginal_bits
#print axioms CQC.Tail.correction
#print axioms CQC.Tail.measured
#print axioms CQC.Tail.paired_bound
#print axioms CQC.Tail.binary_lt_rat
#print axioms CQC.Tail.entropy_seven
#print axioms CQC.Tail.entropy_four
#print axioms CQC.Tail.entropy_one
#print axioms CQC.Tail.rate
#print axioms CQC.Tail.at_four
#print axioms CQC.Tail.at_seven
#print axioms CQC.Tail.partition
#print axioms CQC.Tail.pressure
#print axioms CQC.Tail.term
#print axioms CQC.Tail.binary
#print axioms CQC.Tail.log2pos
#print axioms CQC.Tail.term_zero
#print axioms CQC.Tail.binary_zero
#print axioms CQC.Tail.weight_pos
#print axioms CQC.Tail.atom
#print axioms CQC.Tail.group_bound
#print axioms CQC.Tail.mass_compl
#print axioms CQC.Tail.entropy_groups
#print axioms CQC.Tail.charge
#print axioms CQC.Tail.line
#print axioms CQC.Tail.Endpoints
#print axioms CQC.Tail.small
#print axioms CQC.Tail.large
#print axioms CQC.Tail.interpolate
#print axioms CQC.Tail.first
#print axioms CQC.Tail.mass
#print axioms CQC.Tail.mass_nonneg
#print axioms CQC.Tail.mass_eq
#print axioms CQC.Tail.pressure_first
#print axioms CQC.Tail.pressure_rest
#print axioms CQC.Tail.entropy_upper
#print axioms CQC.Tail.low_entropy
#print axioms CQC.Tail.score_bound
#print axioms CQC.Tail.spectral_profile
#print axioms CQC.Tail.rank_two
#print axioms CQC.Tail.entry
#print axioms CQC.Tail.sum_entry
#print axioms CQC.Tail.expect
#print axioms CQC.Tail.weighted
#print axioms CQC.Tail.Model
#print axioms CQC.Tail.Certificate
#print axioms CQC.Tail.field_mean
#print axioms CQC.Tail.model_profile
#print axioms CQC.Tail.tail_gap
#print axioms CQC.Tail.pot
#print axioms CQC.Tail.between
#print axioms CQC.Tail.point_dual
#print axioms CQC.Tail.hold
#print axioms CQC.Tail.hold_at
#print axioms CQC.Tail.hold_anti
#print axioms CQC.Tail.rearrange
#print axioms CQC.Tail.trace_bound
