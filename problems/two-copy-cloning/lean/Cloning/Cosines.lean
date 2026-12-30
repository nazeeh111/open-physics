import Cloning.Pairs
import Cloning.Directions

/-!
# Address angles in the four-projection formulation

The real inner product is used throughout. This file proves the finite
character calculation, the change of address in the private-space test,
the dual projection estimate, and several scalar consequences of the
two comparisons. The map from channels to records, the numerical tables
of multipliers and the two oriented estimates are separate inputs.
-/

namespace Cloning.Cosines
noncomputable section

open scoped RealInnerProductSpace
open Cloning.Directions

abbrev Address := Fin 2 × Fin 2

def phase (a b : Address) : ℤ :=
  if a = 0 ∨ b = 0 ∨ a = b then 1 else -1

def ch (a b : Address) : ℝ := phase a b

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem first (a b c : Address) : ch (a+b) c = ch a c * ch b c := by
  have h : ∀ i j k : Address, phase (i+j) k = phase i k * phase j k := by decide
  unfold ch
  rw [h, Int.cast_mul]

theorem commute (a b : Address) : ch a b = ch b a := by
  have h : ∀ i j : Address, phase i j = phase j i := by decide
  unfold ch
  rw [h a b]

theorem last (a b c : Address) : ch a (b+c) = ch a b * ch a c := by
  rw [commute a (b+c), first, commute b a, commute c a]

theorem unit (a b : Address) : ch a b ^ 2 = 1 := by
  unfold ch phase
  split <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem orthogonal (a b : Address) :
    ∑ k, ch a k * ch b k = if a = b then 4 else 0 := by
  have h : ∀ i j : Address,
      ∑ k, phase i k * phase j k = if i = j then (4 : ℤ) else 0 := by decide
  unfold ch
  simp only [← Int.cast_mul, ← Int.cast_sum, h]
  split <;> norm_num

/-- The three signs from the address coordinates combine to a Fourier
sign and two signs depending only on the offsets. -/
theorem phases (i j r u p q : Address) :
    ch i j * ch (i+r) (j+q) * ch (i+u) (j+p) =
      ch (i+r+u) (j+p+q) * ch r p * ch u q := by
  simp only [first, last]
  calc
    _ = ch i j ^ 2 * (ch i j * ch i q * ch r j * ch r q *
          ch i p * ch u j * ch u p) := by ring
    _ = (ch r p ^ 2 * ch u q ^ 2) * (ch i j * ch i q * ch r j * ch r q *
          ch i p * ch u j * ch u p) := by simp only [unit i j, unit r p, unit u q, one_mul]
    _ = _ := by ring

theorem shiftPhase (i r b j v : Address) :
    ch i v * ch (i+b) j =
    ch r (v+j) * ch b v * ch (i+(r+b)) (v+j) := by
  rw [first i b, first i (r+b), first r b, last i v j, last b v j]
  calc
    _ = ch r (v+j) ^ 2 * ch b v ^ 2 * (ch i v * (ch i j * ch b j)) := by
        rw [unit r (v+j), unit b v, one_mul, one_mul]
    _ = _ := by ring

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def walsh (f : Address → E) (v : Address) :=
  ∑ i, (ch i v / 2) • f i

theorem walshNorm (f : Address → E) :
    ∑ v, ‖walsh f v‖^2 = ∑ i, ‖f i‖^2 := by
  change ∑ v, ‖combine (fun i => ch i v / 2) f‖^2 = _
  simp only [combine_inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  have h (j : Address) : (∑ v, (ch i v / 2) * (ch j v / 2)) =
      if i = j then 1 else 0 := by
    calc
      _ = (∑ v, ch i v * ch j v)/4 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [orthogonal]; split <;> norm_num
  simp only [← Finset.sum_mul, h]
  simp [real_inner_self_eq_norm_sq]

/-- Moving one offset through the transform. -/
theorem walshShift (f : Address → E) (r b j v : Address) :
    walsh (fun i => ch (i+b) j • f (i+(r+b))) v =
      (ch r (v+j) * ch b v) • walsh f (v+j) := by
  unfold walsh
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (r+b))]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.coe_addRight, smul_smul]
  congr 1
  linear_combination (shiftPhase i r b j v) / 2

def contraction (f : Address → Address → E) (r j i : Address) :=
  (1/2 : ℝ) • ∑ b, ch (i+b) j • f b (i+(r+b))

theorem privateChange (f : Address → Address → E) (r j v : Address) :
    walsh (contraction f r j) v =
    (ch r (v+j)/2) • ∑ b, ch b v • walsh (f b) (v+j) := by
  calc
    _ = (1/2 : ℝ) • ∑ b, walsh (fun i => ch (i+b) j • f b (i+(r+b))) v := by
      unfold walsh contraction
      rw [Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_comm (ch i v / 2) (1/2 : ℝ)]
      simp only [Finset.smul_sum]
    _ = _ := by
      simp only [walshShift, Finset.smul_sum, smul_smul]
      exact Finset.sum_congr rfl fun b _ => by congr 1; ring

theorem privateSquares (f : Address → Address → E) (r j : Address) :
    ∑ i, ‖contraction f r j i‖^2 =
      (∑ v, ‖∑ b, ch b v • walsh (f b) (v+j)‖^2)/4 := by
  rw [← walshNorm, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [privateChange, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, unit]
  ring

theorem innerCoefficient (f : E →ₗ[ℝ] E)
    (hs : ∀ u v, ⟪f u,v⟫ = ⟪u,f v⟫) (hi : ∀ u, f (f u) = f u) (v : E) :
    ‖f v‖^2 = ⟪v,f v⟫ := by
  rw [← real_inner_self_eq_norm_sq, hs, hi]

/-- Reverse the principal-cosine bound. When the residual label D is
tested against an address F, the same bound applies to D after F. -/
theorem reverseBound (D F : E →ₗ[ℝ] E)
    (d : ∀ u v, ⟪D u,v⟫ = ⟪u,D v⟫) (d2 : ∀ u, D (D u) = D u)
    (f : ∀ u v, ⟪F u,v⟫ = ⟪u,F v⟫)
    (h : ∀ u, 2 * ‖F (D u)‖ ≤ ‖D u‖) (v : E) :
    2 * ‖D (F v)‖ ≤ ‖v‖ := by
  by_cases hz : D (F v) = 0
  · simp [hz]
  have hp := norm_pos_iff.mpr hz
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc, ← sq, innerCoefficient D d d2, f]
  exact (mul_le_mul_of_nonneg_left (real_inner_le_norm v (F (D (F v))))
    (by norm_num : (0 : ℝ) ≤ 2)).trans (by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h (F v)) (norm_nonneg v))

theorem contribution (D F C : E →ₗ[ℝ] E)
    (dn : ∀ v, 2 * ‖D (F v)‖ ≤ ‖v‖)
    (sub : ∀ v, F (F v-C v) = F v-C v)
    (orth : ∀ v, D (C v) = 0) (v : E) :
    ‖D (F v)‖^2 ≤ ‖F v-C v‖^2/4 := by
  have h := dn (F v-C v)
  rw [sub, map_sub, orth, sub_zero] at h
  nlinarith only [h, norm_nonneg (D (F v)), norm_nonneg (F v-C v)]

theorem leakage (s h r : ℝ) (q : E →ₗ[ℝ] E) (p : E →ₗ[ℝ] E)
    (hs : ∀ u v, ⟪p u,v⟫ = ⟪u,p v⟫) (hsq : ∀ u, p (p u) = p u)
    (hq : ∀ u v, ⟪q u,v⟫ = ⟪u,q v⟫) (hqq : ∀ u, q (q u) = q u)
    (v : E) (hp : p v = v) (he : p (q v) = s • v)
    (hr : r = ‖v‖^2) (hh : h = ‖q v - p (q v)‖^2) :
    h = s*(1-s)*r := by
  rw [hh, hr, norm_sub_sq_real, innerCoefficient q hq hqq v,
    innerCoefficient p hs hsq (q v)]
  have e : ⟪q v,p (q v)⟫ = s^2*‖v‖^2 := by
    rw [← innerCoefficient p hs hsq, he, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have a : ⟪v,q v⟫ = s * ‖v‖^2 := by
    calc
      _ = ⟪p v,q v⟫ := by rw [hp]
      _ = _ := by rw [hs, he, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [a,e]
  ring

end Hilbert

section Scalar

theorem weights {s d : ℝ} (hc : s^3-2*s^2-17*s+2 = 0)
    (hp : 0 < s) (hd : 2*s*d = (s-2)*(s+1)) : (s-1)*d=8 := by
  apply mul_left_cancel₀ (show 2*s ≠ 0 by positivity)
  linear_combination (s-1)*hd + hc

theorem factor {s t x : ℝ} (hs : s*t=2) (hx : x=2*t) :
    s*t^2 = x := by
  rw [sq, ← mul_assoc, hs, hx]

/-- One scalar coordinate of the mixed 01 cell. -/
theorem crossedSquare {s t x ξ : ℝ} (ht : s*t=2) (hx : x=2*t)
    (a b c e : ℝ) :
    (x*a^2 + 2*x*a*b + 2*b^2) + (2*c^2 + 4*c*e + s*e^2) -
      2*(x*a*c + 2*a*e + ξ*b*c + 2*b*e) =
    s*(e+t*(c-a-b))^2 + (2-x)*(b^2+c^2) + 2*(x-ξ)*b*c := by
  linear_combination -(c-a-b)^2 * (factor ht hx) - 2*e*(c-a-b) * ht

theorem mixedPositive {s t x ξ : ℝ} (hs : 0 ≤ s) (h : |x-ξ| ≤ 2-x)
    (a b c e : ℝ) :
    0 ≤ s*(e+t*(c-a-b))^2 + (2-x)*(b^2+c^2) + 2*(x-ξ)*b*c := by
  have h1 := mul_nonneg (sub_nonneg.mpr (abs_le.mp h).2) (sq_nonneg (b-c))
  have h2 := mul_nonneg (show 0 ≤ 2-x+(x-ξ) by linarith only [(abs_le.mp h).1])
    (sq_nonneg (b+c))
  linarith only [h1,h2,mul_nonneg hs (sq_nonneg (e+t*(c-a-b)))]

theorem diagonalEleven (s a b c d : ℝ) :
    2*a^2+4*a*b+s*b^2+2*c^2+4*c*d+s*d^2-4*(a+b)*(c+d) =
      2*(a+b-c-d)^2 + (s-2)*(b^2+d^2) := by ring

/-- The two oriented error bounds close simultaneously. Quantities a
and b are the square roots of the two sums of cell forms. -/
theorem larger {a b e h L : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h)
    (he : e ≤ h) (hba : b ≤ a) (bad : L < h^2/800)
    (hf : a^2+h^2/400-e*(41*a+21*b+58*h) ≤ L) :
    a ≤ 63*h := by
  by_contra! h'
  have step := mul_le_mul_of_nonneg_right he
    (show 0 ≤ 41*a+21*b+58*h by positivity)
  have pos := mul_pos (sub_pos.mpr h') (show 0 < a+h by linarith only [h',hh])
  linarith only [hf,bad,step,pos,sq_nonneg h,mul_le_mul_of_nonneg_right hba hh]

theorem robust {a b e f h L : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h) (he : 0 ≤ e)
    (he' : e ≤ h) (hf' : f ≤ h)
    (forw : a^2+h^2/400-e*(41*a+21*b+58*h) ≤ L)
    (back : b^2+h^2/400-f*(41*b+21*a+58*h) ≤ L) :
    h^2/800 - 400000000*e^2 ≤ L := by
  by_cases good : h^2/800 ≤ L
  · linarith only [good,sq_nonneg e]
  have hh' := lt_of_not_ge good
  have hbound : b ≤ 63*h := by
    rcases le_total a b with ab|ba
    · exact larger hb ha hh hf' ab hh' back
    · exact ba.trans (larger ha hb hh he' ba hh' forw)
  have z := mul_le_mul_of_nonneg_left hbound he
  have aux : h^2/400 - 421*e^2 - 1381*e*h ≤ L := by
    linarith only [forw,z,sq_nonneg (2*a-41*e),sq_nonneg e]
  linarith only [aux,sq_nonneg (h-552400*e),sq_nonneg e]

theorem spectral {h d L : ℝ} (scale : 320000000000*d ≤ h)
    (bound : h/800-400000000*d ≤ L) : 0 ≤ L := by
  linarith only [scale,bound]

theorem mismatch {x y : ℝ}
    (hy : 0 ≤ y) (hy' : y ≤ 1) :
    x*(1-x) ≤ x*(1-y)+(1-x)*y := by
  linarith only [mul_nonneg hy (sub_nonneg.mpr hy'), sq_nonneg (x-y)]

/-- Upper bound from the coefficient identity. Each H i is the
pairing of a Gram matrix with its positive multiplier. -/
theorem table {ι : Type*} [Fintype ι] {L Δ : ℝ}
    (H : ι → ℝ) (h : ∀ i, 0 ≤ H i) (id : L - Δ/2000 = ∑ i, H i) :
    Δ/2000 ≤ L := by
  apply sub_nonneg.mp
  rw [id]
  exact Finset.sum_nonneg fun i _ => h i

theorem passToScore {N w W Δ L : ℝ} (hn : 0 < N) (hw : 4*N*(w-W) ≥ L)
    (hl : Δ/2000 ≤ L) : W + Δ/(8000*N) ≤ w := by
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  linarith only [hw,hl]

end Scalar

end
end Cloning.Cosines
