import CQC.RootMetric
import CQC.MeanRemainder

/-! The two additional modules prove analytic implications from the
stated certificates. See the paper for the matrix identities. -/

open CQC
open scoped InnerProductSpace

example {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (Q R : RootMetric.Readout (Fin 3) E F)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : Q.Certificate R a b) {s t : E} (hs : ‖s‖ = 1) (ht : ‖t‖ = 1) :
    a*Q.squared s t + b*R.squared s t ≤ ‖s-t‖^2 :=
  Q.chord R ha hb h (hs.trans ht.symm)

#print axioms CQC.RootMetric.diff
#print axioms CQC.RootMetric.chord_step
#print axioms CQC.RootMetric.Readout.chord_le_speed
#print axioms CQC.RootMetric.Readout.score
#print axioms CQC.RootMetric.Readout.tangent
#print axioms CQC.RootMetric.Readout.chord
#print axioms CQC.RootMetric.from_grams
#print axioms CQC.RootMetric.small_skew
#print axioms CQC.RootMetric.small_skew_gap
#print axioms CQC.MeanRemainder.mid_pos
#print axioms CQC.MeanRemainder.inverse_gap
#print axioms CQC.MeanRemainder.dual_bound
#print axioms CQC.MeanRemainder.metric
