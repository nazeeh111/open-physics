import CQC

/-! Check the public lemmas as a downstream client, using the same conventions
as the manuscript. No axioms are postulated by this file. -/

noncomputable section
open CQC
open scoped InnerProductSpace

example {x y z r : ℝ} (hz : 0 < z) (hx : z < x)
    (hr : 0 < r) (hr1 : r < 1) (hsq : r^2 = x^2+y^2+z^2)
    (h : (A x - A z)/(x-z) ≤ A r/r) :
    0 < k r^2 * (r^2-x^2)*(r^2-z^2) - (r^2-k r)^2 * x^2*z^2 :=
  entropy_curvature hz hx hr hr1 hsq h

example {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : a^2+2*a*b/3+b^2 ≤ 1) :
    (a+b+Real.sqrt (a^2+b^2-2*a*b/3))/2 ≤ 1 ∧
       Real.sqrt (a^2+b^2+2*a*b/3) ≤ 1 :=
  Threshold.diameters ha hb ht

example {a b c x y z : ℝ} (ha : a ≤ c) (hb : b ≤ c) (hc : 0 ≤ c)
    (h : Real.sqrt (3/8)*(a+b) ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : x+3/4*y ≤ z) (hz' : y+3/4*x ≤ z) :
    x*a+y*b ≤ z*c :=
  Threshold.line_integrand ha hb hc (Threshold.symmetric hc h) hx hy hz hz'

example {V W I J c m d t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hi : 0 ≤ I) (hj : 0 ≤ J)
    (hV : I ≤ V) (hW : J ≤ W)
    (hc : c^2+d^2 ≤ V*W) (hm : m^2 ≤ (V-I)*(W-J))
    (hd : d^2 ≤ W*I+V*J)
    (h3 : (c+m)^2+9/4*d^2 ≤ (V+2*I)*(W+2*J)) :
    (1-t)^2 * ((V-W+t*(I-J))^2+((1+t)*c+2*t*m)^2) +
      (1-t^2)*d^2 + t^4*(I+J)^2 ≤ ((1-t)*(V+W)+t*(I+J))^2 :=
  Simpson.covariance_square ht ht' hi hj hV hW hc hm hd h3

example {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) (p q v : ℝ) :
    (2/27 : ℝ) * (v^2 * (var t)^2 / 4) ≤ psi t p q v / 6 :=
  jet_bound ht ht' p q v

example : psi (1/2) 0 0 1 / 6 = 1/864 := by
  rw [jet_sharp]
  unfold var
  norm_num

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Q R V : Born.Basis3 E) (s : Fin 3 → ℝ)
    (hm : ∀ i j, ‖⟪Q i,R j⟫_ℂ‖^2 = 1/3) :
    Real.sqrt (3/8)*(Born.excess (Born.diag Q V s)+Born.excess (Born.diag R V s))
    ≤ Born.excess s := by
  rw [mul_add]
  apply Born.threshold Q R V hm s (by positivity) (by positivity)
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/8)]

#print axioms CQC.Born.rays
#print axioms CQC.Born.pair_bound
#print axioms CQC.Born.threshold
#print axioms CQC.radial_slope
#print axioms CQC.entropy_curvature
#print axioms CQC.Threshold.diameters
#print axioms CQC.Threshold.mub_rays
#print axioms CQC.Threshold.symmetric
#print axioms CQC.Threshold.line_integrand
#print axioms CQC.Simpson.bernstein
#print axioms CQC.Simpson.covariance_square
#print axioms CQC.Simpson.simpson_gap
#print axioms CQC.psi_bound
#print axioms CQC.psi_strict
#print axioms CQC.jet_bound
#print axioms CQC.jet_sharp
#print axioms CQC.radial_obstruction

open CQC.Entropy

example {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (Q R L : Basis2 E) (M N : Born.Basis3 F)
    {w : Fin 2 → F} (hw : Orthonormal ℂ w) :
    let p : Fin 2 → ℝ := ![1,0]
    mutualBits (schmidtTable L w p Q M) + mutualBits (schmidtTable L w p R N) ≤ 0 := by
  let p : Fin 2 → ℝ := ![1,0]
  have hp : ∀ a, 0 ≤ p a := by intro a; fin_cases a <;> simp [p]
  have ht : ∑ a, p a = 1 := by simp [p,Fin.sum_univ_two]
  have h := (pure_cqc L hw hp ht Q R M N).2.2
  simpa [p,bits,entropy,Fin.sum_univ_two] using h

example {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (Q R L : Basis2 E) (hm : ∀ i j, ‖⟪Q i,R j⟫_ℂ‖^2 = 1/2)
    (M N V : Born.Basis3 F) (W : Fin 2 → Born.Basis3 F)
    {p : Fin 2 → Fin 3 → ℝ} (hp : ∀ i j, 0 ≤ p i j) (ht : ∑ i, ∑ j, p i j = 1) :
    let w := fun i j => W i j
    mutualBits (recordTable Q L M w p) + mutualBits (recordTable R L N w p) ≤
      bits (firstMarg p) + bits (avgDiag V w p) - bits (fun a : Fin 2 × Fin 3 => p a.1 a.2) :=
  classical_qubit_cqc Q R L hm M N V (fun i => (W i).orthonormal) hp ht

example {s x y : ℝ} (hs : 0 ≤ s) (h : x ≠ 0 ∨ y ≠ 0) :
    0 < Stability.U (3/11) s * x^2 + 2*Stability.W (3/11) s*x*y +
      Stability.L (3/11) s*y^2 :=
  Stability.record_form le_rfl hs h

#print axioms CQC.Entropy.scaled_log_comparison
#print axioms CQC.Entropy.resolvent_measurement
#print axioms CQC.Entropy.measured_support
#print axioms CQC.Entropy.measurement_dpi
#print axioms CQC.Entropy.holevo
#print axioms CQC.Entropy.schmidt_mass
#print axioms CQC.Entropy.schmidt_information
#print axioms CQC.Entropy.pure_cqc
#print axioms CQC.Entropy.bsc_dpi
#print axioms CQC.Entropy.bsc_information
#print axioms CQC.Entropy.complementary_axes
#print axioms CQC.Entropy.classical_qubit_cqc
#print axioms CQC.Entropy.pinched_measurement
#print axioms CQC.Entropy.diagonal_marginal_cqc
#print axioms CQC.Stability.record_form
#print axioms CQC.Stability.limiting_record
#print axioms CQC.Stability.plane_identity
#print axioms CQC.Stability.plane_bound
#print axioms CQC.Stability.plane_pos

/- Pinched block spectra in a 2 by 3 system. No full-rank hypothesis. -/
open CQC.Entropy.Pinch
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U V W R : OrthonormalBasis (Fin 2 × Fin 3) ℂ E)
    {l : Fin 2 × Fin 3 → ℝ} (hl : ∀ j, 0 ≤ l j)
    (hv : Aligned (left U V) l (left V R))
    (hw : Aligned (left U W) l (left W R)) (ht : Transverse V W R) :
    bits (born R U l) + bits l ≤ bits (born V U l) + bits (born W U l) :=
  entropy_square U V W R hl hv hw ht

#print axioms CQC.Entropy.Pinch.resolvent
#print axioms CQC.Entropy.Pinch.coarse
#print axioms CQC.Entropy.Pinch.pinching_dpi
#print axioms CQC.Entropy.Pinch.entropy_square
#print axioms CQC.Entropy.unbiased_law
#print axioms CQC.Entropy.pinching_uncertainty
#print axioms CQC.Entropy.complementary_entropy
#print axioms CQC.Entropy.unbiased_diagonal_cqc

#print axioms CQC.Entropy.crossed

#print axioms CQC.Entropy.Equator.dephase
#print axioms CQC.Entropy.fair_ensemble
#print axioms CQC.Entropy.fair_cqc

/- Downstream instances of the measured inequalities. -/
open CQC.Entropy.Recovery

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Q U V : OrthonormalBasis (Fin 3) ℂ E) {l m : Fin 3 → ℝ}
    (hl : ∀ a, 0 ≤ l a) (hm : ∀ b, 0 ≤ m b) (hs : Supported U V l m) :
    let p := born Q U l
    let q := born Q V m
    let r := fun i => Real.sqrt (p i / q i)
    (2-Real.sqrt 2) *
      (∑ i, ∑ j, ‖root Q U l i j - (r j : ℂ)*root Q V m i j‖^2) ≤
      quantumD U V l m - classicalD p q :=
  measured_gain Q U V hl hm hs

example {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (U V : OrthonormalBasis (Fin 2 × Fin 3) ℂ E)
    (W D : OrthonormalBasis (Fin 3 × Fin 2) ℂ E)
    (X Z S₁ : Basis2 F) (Q R S₂ : OrthonormalBasis (Fin 3) ℂ G)
    {b : Fin 2 → Fin 3 → G} {w : Fin 3 → Fin 2 → F}
    (hb : ∀ i, Orthonormal ℂ (b i)) (hw : ∀ j, Orthonormal ℂ (w j))
    {l : Fin 2 × Fin 3 → ℝ} (hl : ∀ k, 0 ≤ l k)
    (hV : Aligned (left U V) l (left V D)) (hW : Aligned (left U W) l (left W D))
    (hx : ∀ j i k a, ⟪D (j,i),W (k,a)⟫_ℂ = if j = k then ⟪X i,w k a⟫_ℂ else 0)
    (hq : ∀ j i k a, ⟪D (j,i),V (k,a)⟫_ℂ = if i = k then ⟪Q j,b k a⟫_ℂ else 0)
    (hm : ∀ i j, ‖⟪X i,Z j⟫_ℂ‖^2 = 1/2)
    (hf : ∀ i, avgDiag X w (grid (born W U l)) i = 1/2) :
    let v := grid (born V U l)
    let u := grid (born W U l)
    mutualBits (table Z w u) + mutualBits (table R b v) ≤
      bits (avgDiag S₁ w u) + bits (avgDiag S₂ b v) - bits l :=
  fair_cqc U V W D X Z Q R S₁ S₂ hb hw hl hV hW (by
    intro j i k a
    rw [hx]
    by_cases h : j = k <;> simp [h]) (by
    intro j i k a
    rw [hq]) hm hf

#print axioms CQC.Entropy.Recovery.tangent
#print axioms CQC.Entropy.Recovery.response
#print axioms CQC.Entropy.Recovery.coefficient
#print axioms CQC.Entropy.Recovery.measurement_pairs
#print axioms CQC.Entropy.Recovery.measured_gain
#print axioms CQC.Entropy.Recovery.root_square
#print axioms CQC.Entropy.Recovery.roots_equal
#print axioms CQC.Entropy.Recovery.measurement_equality
#print axioms CQC.Entropy.Recovery.ensemble_loss
#print axioms CQC.Entropy.Recovery.holevo_gain
#print axioms CQC.Entropy.Recovery.holevo_equality

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Q V : OrthonormalBasis (Fin 3) ℂ E)
    (U : Fin 2 → OrthonormalBasis (Fin 3) ℂ E) {l : Fin 2 → Fin 3 → ℝ}
    (hl : ∀ j a, 0 ≤ l j a)
    (hV : born Q V (avgDiag V (fun j => U j) l) = secondMarg (table Q (fun j => U j) l))
    (he : bits (avgDiag V (fun j => U j) l) - conditionalBits l =
      mutualBits (table Q (fun j => U j) l)) :
    let m := avgDiag V (fun j => U j) l
    let p := table Q (fun j => U j) l
    let f := fun j i => p j i / secondMarg p i
    ∀ j i k, (f j i:ℂ) * entry V m (Q i) (Q k) =
      (f j k:ℂ) * entry V m (Q i) (Q k) := by
  intro m p f j i k
  have h := holevo_equality Q V U hl hV he.le j i k
  exact h.1.symm.trans h.2

#print axioms CQC.Cap.two_rays
#print axioms CQC.Cap.cap_basis
#print axioms CQC.Cap.conditional_cap
#print axioms CQC.Phase.radial_quadratic
#print axioms CQC.Phase.wedge_increase
#print axioms CQC.Phase.phase_loss
#print axioms CQC.Entropy.Recovery.measured_aligned
#print axioms CQC.Entropy.Recovery.minor_cost
#print axioms CQC.Entropy.Recovery.minor_sum
#print axioms CQC.Entropy.Recovery.holevo_minors

example : CQC.Phase.radial 0 + 1/2 ≤ CQC.Phase.radial 1 := by
  linarith only [CQC.Phase.radial_quadratic (r := 0) (t := 1)
    (by norm_num) (by norm_num) (by norm_num)]

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Q R V : OrthonormalBasis (Fin 2) ℂ E)
    (hm : ∀ i k, ‖⟪Q i,R k⟫_ℂ‖^2 ≤ 2/3) :
    let p : Fin 2 → ℝ := fun j => if j = 0 then 1 else 0
    (∀ i, 9/100 ≤ CQC.Cap.weight Q V p i) ∨ (∀ i, 9/100 ≤ CQC.Cap.weight R V p i) := by
  intro p
  apply CQC.Cap.cap_basis Q R V _ _ hm
  · intro i
    unfold p
    split <;> norm_num
  · norm_num [Fin.sum_univ_two,p]

#print axioms CQC.Entropy.group_preserves
#print axioms CQC.Entropy.mean_grouping
#print axioms CQC.Entropy.two_level_reduction
#print axioms CQC.Entropy.event_exists
#print axioms CQC.Entropy.event_reduction

example (p : Fin 2 → Fin 3 → ℝ) (z : Fin 3 → ℝ)
    (hz : ∀ j, p 0 j - p 1 j = z j * secondMarg p j) (h : z 1 = z 2) :
    ∃ a, mutualBits (grouped p (CQC.Entropy.event a)) = mutualBits p :=
  event_exists p z hz (Or.inr (Or.inr h))

#print axioms CQC.Flag.extra_term
#print axioms CQC.Flag.psd
#print axioms CQC.Flag.nonnegative_multiplier
#print axioms CQC.Flag.positive_part
#print axioms CQC.Flag.rank_one
#print axioms CQC.Flag.determinant

#print axioms CQC.Fisher.logMean_pos
#print axioms CQC.Fisher.logMean_deficit
#print axioms CQC.Fisher.entry_deficit
#print axioms CQC.Fisher.trial_bound
#print axioms CQC.Fisher.dual
#print axioms CQC.Fisher.empty
#print axioms CQC.Fisher.score
#print axioms CQC.Fisher.mass_born
#print axioms CQC.Fisher.total
#print axioms CQC.Fisher.metric
#print axioms CQC.Fisher.gap

example (p : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i) (N : Fin 3 → Fin 3 → ℂ)
    (hs : CQC.Fisher.Supported p N) (v : Fin 3 → ℂ) (hm : CQC.Fisher.mass p v = 0) :
    CQC.Fisher.paired N (CQC.Fisher.ray v) = 0 :=
  CQC.Fisher.empty hp hs v hm

#print axioms CQC.Born.unit_mass_unbiased
#print axioms CQC.Born.disjoint_obstruction
#print axioms CQC.Born.split_readout
#print axioms CQC.Fisher.weighted_metric
#print axioms CQC.Fisher.large_outcome_gain
#print axioms CQC.Fisher.variance_nonneg
#print axioms CQC.Fisher.zero_variance_iff

#print axioms CQC.Tradeoff.logMean_sq
#print axioms CQC.Tradeoff.logMean_simpson
#print axioms CQC.Tradeoff.simpson
#print axioms CQC.Tradeoff.from_forms
#print axioms CQC.Tradeoff.split_bound
#print axioms CQC.Tradeoff.bound
#print axioms CQC.Tradeoff.weight_gt
#print axioms CQC.Tradeoff.weight_boundary
#print axioms CQC.Tradeoff.metric
#print axioms CQC.Tradeoff.weight_one
#print axioms CQC.Tradeoff.edge
#print axioms CQC.Tradeoff.relative
#print axioms CQC.Tradeoff.ratio
#print axioms CQC.Jordan.mixed
#print axioms CQC.Jordan.pair
#print axioms CQC.Jordan.product_estimate
#print axioms CQC.Jordan.norm_budget
#print axioms CQC.Jordan.results

example (v : Fin 3 → ℝ) (hv : ∀ i, -1 ≤ v i ∧ v i ≤ 1)
    (L : Fin 3 → Fin 3 → ℂ) :
    (∑ i, ∑ j, ((v i+v j)/2)^2*‖L i j‖^2) ≤
       ∑ i, ∑ j, ‖(Real.sqrt (1+v i):ℂ)*L i j-
          (Real.sqrt (1-v j):ℂ)*star (L j i)‖^2 :=
  CQC.Jordan.product_estimate v hv L

example {r q h c g : ℝ} (hc : CQC.Tradeoff.Comparison r q h)
    (h0 : 3/4 ≤ c) (h1 : c < 1) (hg : h-r-(1-c)*q ≤ g) (hne : g < 0) :
    q * (Real.sqrt 3 - Real.sqrt (2*(1-c)))^2 < r :=
  CQC.Tradeoff.ratio hc h0 h1 hg hne
