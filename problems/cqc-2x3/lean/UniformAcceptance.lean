import CQC.UniformCuts
import CQC.UniformTables
import CQC.UniformMatrix


open CQC.UniformTables CQC.UniformCuts CQC.UniformMatrix
open scoped ComplexOrder

-- The finite-law conclusion at the type used in the article.
example {ι κ : Type*} [Fintype ι] [Fintype κ] {e f r g m : ℝ}
    (Q : Law ι e 1 r g) (R : Law κ 1 f r g)
    (he : 0 < e) (hf : 0 < f) (hf' : f ≤ 113/100)
    (hr : 0 < r) (hg : 0 ≤ g) (hg' : g ≤ 25)
    (hm : 0 < m) (hm' : m^2 ≤ 1/2)
    (hw : ∀ i, Q.w i ≠ 0 → m^2 ≤ Q.w i)
    (hc : -(g*r/m+2*Real.sqrt (f*r)) ≤ g*r*(∑ i, R.w i*R.Z i*R.X i^2)) :
    ¬ 360*e ≤ m :=
  not_le.mpr (separation Q R he hf hf' hr hg hg' hm hm' hw hc)

-- The perturbations at the scale in the two cases, including z = 0.
example (z : ℂ) (h : ‖z‖ ≤ 1/500000) :
    (correction (1/400) (1/400) z).PosSemidef :=
  small z (by norm_num) (by linarith only [h])

example (z : ℂ) : (correction (2*‖z‖) (‖z‖/2) z).PosSemidef := large z

-- Final obstruction for each side of the mass split.
example {s e y : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/500000) (he : 1/630 < e)
    (hy : 0 ≤ y) (hy' : y^2 = 1-2*s) :
    ¬ 5/(23*(201/200))*(y-2*(s/e))^2 ≤ 107/500+534*(s/e)^2 :=
  not_le.mpr (small_side hs hs' he hy hy')

example {s d t b : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/500000)
    (hb : 0 < b) (ht : 0 ≤ t)
    (hu : 5/(23*(1+4*s))*t ≤ d+9/2*s*b)
    (hk : d ≤ 107/500*t) (hl : (9/100:ℝ)^2*b ≤ (1+2*s)*d) : False :=
  large_side hs hs' hb ht hu hk hl


#print axioms CQC.UniformCuts.remainder
#print axioms CQC.UniformCuts.sum_error
#print axioms CQC.UniformCuts.hidden
#print axioms CQC.UniformCuts.limit_product
#print axioms CQC.UniformCuts.moment
#print axioms CQC.UniformCuts.cap
#print axioms CQC.UniformCuts.compare
#print axioms CQC.UniformCuts.positive_mass
#print axioms CQC.UniformCuts.cost
#print axioms CQC.UniformCuts.small_side
#print axioms CQC.UniformCuts.large_side

#print axioms CQC.UniformTables.pairing
#print axioms CQC.UniformTables.local_plane
#print axioms CQC.UniformTables.tangent
#print axioms CQC.UniformTables.residual_bound
#print axioms CQC.UniformTables.fourth
#print axioms CQC.UniformTables.first
#print axioms CQC.UniformTables.second
#print axioms CQC.UniformTables.separation

#print axioms CQC.UniformMatrix.associator
#print axioms CQC.UniformMatrix.cancellation
#print axioms CQC.UniformMatrix.support
#print axioms CQC.UniformMatrix.gram
#print axioms CQC.UniformMatrix.phase
#print axioms CQC.UniformMatrix.small
#print axioms CQC.UniformMatrix.large
#print axioms CQC.UniformMatrix.path
#print axioms CQC.UniformMatrix.add_cost
