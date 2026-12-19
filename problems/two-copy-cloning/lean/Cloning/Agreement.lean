import Cloning.Resolvent

/-!
# Endpoint agreement at arbitrary symmetric weights

The linear map below is twice the mixed contraction. Its source vector
is the unnormalized pair (M,N) of the paper, of squared norm two.
The proofs work in real inner product spaces. The abstract support
and compression hypotheses are listed in Arm below.
-/
namespace Cloning.Agreement
noncomputable section
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem supportCauchy (x y : E) (h : ⟪x,y⟫ = 1) :
    1 ≤ ‖x‖^2 * ‖y‖^2 := by
  rw [← mul_pow]
  have k : 1 ≤ ‖x‖ * ‖y‖ := by
    linarith only [h, real_inner_le_norm x y]
  nlinarith only [k, sq_nonneg (‖x‖ * ‖y‖ - 1)]

theorem supportEquality (x y : E) (h : ⟪x,y⟫ = 1)
    (hx : ‖x‖^2 = 2) (hy : ‖y‖^2 = 1/2) : x = (2:ℝ) • y := by
  have v : ‖x - (2:ℝ) • y‖^2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num),
      real_inner_smul_right, mul_pow, hx, hy, h]
    norm_num
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp v))

theorem supportSum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hprod : 1 ≤ 4*a*b) : 1 ≤ a+b := by
  have h : 1 ≤ (a+b)^2 := by linarith only [hprod,sq_nonneg (a-b)]
  by_contra! hlt
  have hn := mul_neg_of_neg_of_pos (sub_neg.mpr hlt)
    (show 0 < a+b+1 by linarith only [ha,hb])
  linarith only [h, hn]

theorem supportSharp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hprod : 1 ≤ 4*a*b) (hsum : a+b ≤ 1) : a=1/2 ∧ b=1/2 := by
  have he := le_antisymm hsum (supportSum ha hb hprod)
  have hz : (a-b)^2 = 0 := by
    apply le_antisymm _ (sq_nonneg _)
    have hu : (a+b)^2 = 1 := by rw [he,one_pow]
    linarith only [hprod,hu]
  have eq := sq_eq_zero_iff.mp hz
  constructor <;> linarith only [he,eq]

/-- A local mixed compression with support P. In the matrix setting
P acts by left multiplication for one arm and right multiplication
for the other. C is the conditional expectation onto the appropriate
commutant and L is the Hilbert--Schmidt reflection. -/
structure Arm (P C L : E →ₗ[ℝ] E) (x y : E) : Prop where
  sym : ∀ u v, ⟪P u,v⟫ = ⟪u,P v⟫
  idem : ∀ u, P (P u) = P u
  hold : P x = x
  fixed : C x = x
  self : ∀ u v, ⟪C u,v⟫ = ⟪u,C v⟫
  shrinks : ∀ u, ‖C u‖ ≤ ‖u‖
  commute : ∀ u, P (C u) = C (P u)
  preserves : ∀ u, P (L u) = L (P u)
  half : P (C (L y)) = (1/2:ℝ) • x
  mass : ‖x‖ = 1

section Support
variable {P Q C D L : E →ₗ[ℝ] E} {x y : E}

theorem pieces (P : E →ₗ[ℝ] E)
    (adj : ∀ u v, ⟪P u,v⟫ = ⟪u,P v⟫)
    (idem : ∀ u, P (P u) = P u) (v : E) :
    ‖v - P v‖^2 = ‖v‖^2 - ‖P v‖^2 := by
  have he : ⟪v,P v⟫ = ‖P v‖^2 := by
    rw [← real_inner_self_eq_norm_sq,adj v (P v),idem]
  rw [norm_sub_sq_real,he]
  ring

theorem Arm.overlap (h : Arm P C L x y) : ⟪x,L y⟫ = 1/2 := by
  calc
    _ = ⟪P x,L y⟫ := by rw [h.hold]
    _ = ⟪x,P (L y)⟫ := h.sym _ _
    _ = ⟪C x,P (L y)⟫ := by rw [h.fixed]
    _ = ⟪x,P (C (L y))⟫ := by rw [h.self,h.commute]
    _ = _ := by rw [h.half,real_inner_smul_right, real_inner_self_eq_norm_sq,h.mass]; norm_num

theorem Arm.deficit (h : Arm P C L x y) (iso : ∀ v, ‖L v‖=‖v‖) (hy : ‖y‖=1) :
    ‖C (L y)‖^2 ≤ 5/4 - ‖P y‖^2 := by
  have hs := h.shrinks (L (y-P y))
  rw [iso,map_sub L,← h.preserves,map_sub C,← h.commute] at hs
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hs 2
  rw [pieces P h.sym h.idem (C (L y)),pieces P h.sym h.idem y,h.half,
      norm_smul,Real.norm_of_nonneg (by norm_num),h.mass,hy] at hsq
  linarith only [hsq]

theorem cross (h : Arm P C L x y) (g : Arm Q D L y x)
    (pq : ∀ v, Q (P v) = P (Q v)) :
    ⟪Q x,L (P y)⟫ = 1/2 := by
  rw [g.sym,g.preserves,pq,g.hold,← h.preserves,← h.sym,h.hold,h.overlap]

theorem product (h : Arm P C L x y) (g : Arm Q D L y x)
    (pq : ∀ v, Q (P v) = P (Q v)) (iso : ∀ v, ‖L v‖=‖v‖) :
    1 ≤ 4*‖P y‖^2*‖Q x‖^2 := by
  have r := real_inner_le_norm (Q x) (L (P y))
  rw [cross h g pq,iso] at r
  have l := mul_nonneg (sub_nonneg.mpr r)
    (show 0 ≤ ‖Q x‖*‖P y‖+1/2 by positivity)
  linarith only [l]

theorem aligned (h : Arm P C L x y) (g : Arm Q D L y x)
    (pq : ∀ v, Q (P v) = P (Q v)) (iso : ∀ v, ‖L v‖=‖v‖)
    (tight : ‖C (L y)‖^2 + ‖D (L x)‖^2 = 3/2) : Q x = L (P y) := by
  have hl := h.deficit iso g.mass
  have hr := g.deficit iso h.mass
  have v : ‖Q x-L (P y)‖^2 = 0 := by
    rw [norm_sub_sq_real, cross h g pq, iso]
    apply le_antisymm
    · linarith only [hl,hr,tight]
    · linarith only [supportSum (sq_nonneg _) (sq_nonneg _) (product h g pq iso)]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp v))

end Support

variable (M : E →ₗ[ℝ] E)
variable (s : ℝ) (hs : 2 < s)
  (sym : ∀ x y : E, ⟪M x,y⟫ = ⟪x,M y⟫)
  (cap : ∀ x : E, ‖M x‖ ≤ 2 * ‖x‖)

include hs sym cap in
theorem resolventMajorant (z : E) :
    denom s * ⟪s • z - M z,z⟫ ≤ Jform M s (s • z - M z) := by
  let y := z + M z
  have hp : 0 ≤ ‖(2:ℝ) • y - M y‖^2 +
      (s-2) * (2*‖y‖^2 - ⟪y,M y⟫) := by
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith [hs])
      (sub_nonneg.mpr (limits M cap y).2))
  have he : Jform M s (s • z - M z) - denom s * ⟪s • z - M z,z⟫ =
      ‖(2:ℝ) • y - M y‖^2 + (s-2) * (2*‖y‖^2 - ⟪y,M y⟫) := by
    simp only [Jform, denom, y, ← real_inner_self_eq_norm_sq, map_add, map_sub, map_smul,
      real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, sym]
    ring
  exact sub_nonneg.mp (he.symm ▸ hp)

include cap hs in
theorem resolventExists [FiniteDimensional ℝ E] (H : E) :
    ∃ z : E, s • z - M z = H := by
  let L := s • (LinearMap.id : E →ₗ[ℝ] E) - M
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    change s • x - M x = 0 at hx
    have h := cap x
    rw [← sub_eq_zero.mp hx, norm_smul, Real.norm_of_nonneg (by linarith [hs])] at h
    by_contra he
    have hp := mul_pos (show 0 < s-2 by linarith [hs]) (norm_pos_iff.mpr he)
    linarith
  exact (LinearMap.injective_iff_surjective.mp inj) H

include hs sym cap in
lemma squareBound (z w : E) :
    8 * ⟪s • z - M z,w⟫ + ⟪w,M w⟫ ≤ s*‖w‖^2 + 16 * ⟪s • z - M z,z⟫ := by
  let d := w - (4:ℝ) • z
  have h : ⟪d,M d⟫ ≤ s*‖d‖^2 := le_trans (limits M cap d).2
    (mul_le_mul_of_nonneg_right (by linarith [hs]) (sq_nonneg _))
  have hw := sym z w
  simp only [d, ← real_inner_self_eq_norm_sq, map_sub, map_smul,
    real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
    real_inner_comm z w, real_inner_comm (M z) w, real_inner_comm (M w) z,
    real_inner_comm (M z) z] at h ⊢
  rw [real_inner_comm (M w) z] at hw
  linarith only [hw,h]

include hs sym cap in
/-- Inequality after multiplying by the positive denominator. -/
theorem quadratic [FiniteDimensional ℝ E] (z x : E) :
    denom s * (8 * ⟪z,x⟫ + ⟪x,M x⟫ - s*‖x‖^2) ≤ 16 * Jform M s z := by
  obtain ⟨v,hv⟩ := resolventExists M s hs cap z
  have r := resolventMajorant M s hs sym cap v
  have g := squareBound M s hs sym cap v x
  rw [hv] at r g
  have hd : 0 ≤ denom s := mul_nonneg (by linarith only [hs]) (sq_nonneg _)
  linarith only [r,mul_le_mul_of_nonneg_left g hd]

theorem momentBound (z : E) (a b : ℝ) (hn : ‖z‖^2 = 2)
    (hfirst : ⟪z,M z⟫ = 2) (hnext : ‖M z‖^2 ≤ 10-4*(a+b)) :
    Jform M s z ≤ 2*s*(s+1) - 4*(a+b-1) := by
  rw [Jform,hn,hfirst]
  linarith only [hnext]

theorem mul_eq_mul_right_for_weights (u : ℝ) {a b : ℝ} (h : a = b) :
    a*(u+1)=b*(u+1) := by rw [h]

include hs sym cap in
/-- Support sum surplus is retained at every weight. -/
theorem weighted [FiniteDimensional ℝ E] (z x : E) (a b c e : ℝ)
    (hn : ‖z‖^2 = 2) (hfirst : ⟪z,M z⟫ = 2)
    (hnext : ‖M z‖^2 ≤ 10-4*(a+b))
    (he : (e-1)*(s-2)*(s+1) = 16*s) :
    denom s * (8*⟪z,x⟫ + ⟪x,M x⟫ - s*‖x‖^2 - 2*(e-c)) ≤
      -64*(a+b-1) - 2*denom s*(1-c) := by
  have h := quadratic M s hs sym cap z x
  have g := momentBound M s z a b hn hfirst hnext
  unfold denom at h ⊢
  linarith only [h,g,mul_eq_mul_right_for_weights s he]

include hs sym cap in
theorem comparison [FiniteDimensional ℝ E] (z x : E) (a b c e : ℝ)
    (hn : ‖z‖^2 = 2) (hfirst : ⟪z,M z⟫ = 2)
    (hnext : ‖M z‖^2 ≤ 10-4*(a+b))
    (he : (e-1)*(s-2)*(s+1) = 16*s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hprod : 1 ≤ 4*a*b) (hc : c ≤ 1) :
    8*⟪z,x⟫ + ⟪x,M x⟫ - s*‖x‖^2 - 2*(e-c) ≤ 0 := by
  have h := weighted M s hs sym cap z x a b c e hn hfirst hnext he
  have hd : 0 < denom s := mul_pos (by linarith only [hs])
    (pow_pos (by linarith only [hs]) 2)
  apply (mul_le_mul_iff_of_pos_left hd).mp
  rw [mul_zero]
  linarith only [h, supportSum ha hb hprod, mul_nonneg hd.le (sub_nonneg.mpr hc)]

include hs sym cap in
theorem equality [FiniteDimensional ℝ E] (z x : E) (a b c e : ℝ)
    (hn : ‖z‖^2 = 2) (hfirst : ⟪z,M z⟫ = 2)
    (hnext : ‖M z‖^2 ≤ 10-4*(a+b))
    (he : (e-1)*(s-2)*(s+1) = 16*s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hprod : 1 ≤ 4*a*b) (hc : c ≤ 1)
    (heq : 8*⟪z,x⟫ + ⟪x,M x⟫ - s*‖x‖^2 - 2*(e-c) = 0) :
    a=1/2 ∧ b=1/2 ∧ c=1 ∧ ‖M z‖^2=6 := by
  have h := weighted M s hs sym cap z x a b c e hn hfirst hnext he
  have hd : 0 < denom s := mul_pos (by linarith only [hs])
    (pow_pos (by linarith only [hs]) 2)
  rw [heq,mul_zero] at h
  have hv := mul_nonneg hd.le (sub_nonneg.mpr hc)
  have hab := supportSum ha hb hprod
  obtain ⟨e₁,e₂⟩ := supportSharp ha hb hprod (by linarith only [h,hv])
  have ce : c=1 := by
    apply le_antisymm hc
    apply (mul_le_mul_iff_of_pos_left hd).mp
    linarith only [h,hab]
  refine ⟨e₁,e₂,ce,?_⟩
  have q := quadratic M s hs sym cap z x
  rw [Jform,hn,hfirst,sub_eq_zero.mp heq,ce,denom] at q
  apply le_antisymm
  · linarith only [e₁,e₂,hnext]
  · linarith only [q,mul_eq_mul_right_for_weights s he]

section Reduction
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {P Q C D L : H →ₗ[ℝ] H} {x y : H}

include hs sym cap in
/-- Use the compression equations to obtain the moments and conclude.
The two spaces can be different. The last three hypotheses express
the identification of z with (x,y) and the mixed block action. -/
theorem fromSupports [FiniteDimensional ℝ E] (z v : E) (c e : ℝ)
    (he : (e-1)*(s-2)*(s+1) = 16*s) (hc : c ≤ 1)
    (h : Arm P C L x y) (g : Arm Q D L y x)
    (pq : ∀ u, Q (P u) = P (Q u)) (iso : ∀ u, ‖L u‖=‖u‖)
    (hn : ‖z‖^2 = ‖x‖^2 + ‖y‖^2)
    (hfirst : ⟪z,M z⟫ = 2*⟪x,L y⟫ + 2*⟪y,L x⟫)
    (hnext : ‖M z‖^2 = 4*(‖C (L y)‖^2 + ‖D (L x)‖^2)) :
    8*⟪z,v⟫ + ⟪v,M v⟫ - s*‖v‖^2 - 2*(e-c) ≤ 0 := by
  rw [h.mass,g.mass] at hn
  rw [h.overlap,g.overlap] at hfirst
  have hl := h.deficit iso g.mass
  have hr := g.deficit iso h.mass
  exact comparison M s hs sym cap z v (‖P y‖^2) (‖Q x‖^2) c e
    (by linarith only [hn]) (by linarith only [hfirst])
    (by linarith only [hl,hr,hnext]) he (sq_nonneg _) (sq_nonneg _)
    (product h g pq iso) hc

end Reduction

end
end Cloning.Agreement
