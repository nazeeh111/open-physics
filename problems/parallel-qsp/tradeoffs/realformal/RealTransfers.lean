import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Bounded positive integer transfers on unequal spacings

A finite pigeonhole construction for the first-moment condition of
“Sharp balanced factorization on an interval for polynomials with real
zeros”, section on integer transfers. The constants are explicit.
-/

noncomputable section
namespace RealSplit
open Finset

/-- Two of the Q+1 fractional parts fall in the same one of Q intervals.
The multiplier is positive. The integer approximation may have either sign. -/
theorem small_residual (x : ℝ) {Q : ℕ} (hQ : 0 < Q) :
    ∃ q : ℕ, 0 < q ∧ q ≤ Q ∧ ∃ p : ℤ, |(q : ℝ) * x - (p : ℝ)| < 1 / Q := by
  let t : ℕ → ℝ := fun i => Int.fract ((i : ℝ) * x) * Q
  let bin : ℕ → ℕ := fun i => ⌊t i⌋₊
  have hpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have ht (i : ℕ) : 0 ≤ t i :=
    mul_nonneg (Int.fract_nonneg _) hpos.le
  have hmap : ∀ i ∈ range (Q + 1), bin i ∈ range Q := by
    intro i _
    exact mem_range.mpr ((Nat.floor_lt (ht i)).mpr
      (mul_lt_of_lt_one_left hpos (Int.fract_lt_one _)))
  obtain ⟨i, hi, j, hj, hne, heq⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (by simp : (range Q).card < (range (Q+1)).card) hmap
  have hpair : ∃ a b : ℕ, a < b ∧ b ≤ Q ∧ bin a = bin b := by
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨i,j,h,by omega,heq⟩
    · exact ⟨j,i,h,by omega,heq.symm⟩
  obtain ⟨a,b,hab,hb,he⟩ := hpair
  have hta : (bin a : ℝ) ≤ t a := Nat.floor_le (ht a)
  have htb : (bin b : ℝ) ≤ t b := Nat.floor_le (ht b)
  have hua : t a < (bin a : ℝ) + 1 := Nat.lt_floor_add_one _
  have hub : t b < (bin b : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [he] at hta hua
  have hsmall : |t b - t a| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  refine ⟨b-a, by omega, by omega, ⌊(b : ℝ)*x⌋-⌊(a : ℝ)*x⌋, ?_⟩
  rw [lt_div_iff₀ hpos, ← abs_of_pos hpos, ← abs_mul]
  convert hsmall using 2
  rw [Nat.cast_sub hab.le, Int.cast_sub]
  simp only [t, Int.fract]
  ring

/-- Approximating a fraction strictly inside (0,1) gives two positive
natural counts. Their sum is a multiple of m between m and Qm. -/
theorem positive_counts {p : ℝ} {m Q : ℕ} (hQ : 0 < Q)
    (hp : 2 ≤ (m : ℝ)*p) (hq : 2 ≤ (m : ℝ)*(1-p)) :
    ∃ j k : ℕ, 0 < j ∧ 0 < k ∧ m ≤ j+k ∧ j+k ≤ Q*m ∧
      |((j:ℝ)+(k:ℝ))*p - j| < 1 / Q := by
  obtain ⟨d, hd, hd', b, hb⟩ := small_residual ((m:ℝ)*p) hQ
  have hQ' : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hone : (1:ℝ) / Q ≤ 1 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < Q)]
    simpa using hQ'
  have hbp : 2 ≤ (d:ℝ)*((m:ℝ)*p) :=
    hp.trans (le_mul_of_one_le_left (by linarith) hd1)
  have hbq : 2 ≤ (d:ℝ)*((m:ℝ)*(1-p)) :=
    hq.trans (le_mul_of_one_le_left (by linarith) hd1)
  have hh := abs_lt.mp (hb.trans_le hone)
  have blo : 0 < b := by
    have : (0:ℝ) < b := by linarith only [hbp,hh.2]
    exact_mod_cast this
  have bhi : b < ((d*m:ℕ):ℤ) := by
    have : (b:ℝ) < (d:ℝ)*m := by linarith only [hbq,hh.1]
    exact_mod_cast this
  let j := b.toNat
  have hj : (j:ℤ) = b := Int.toNat_of_nonneg blo.le
  have hj' : j < d*m := by omega
  refine ⟨j,d*m-j,by omega,by omega,?_,?_,?_⟩
  · rw [Nat.add_sub_of_le hj'.le]
    simpa using Nat.mul_le_mul_right m hd
  · rw [Nat.add_sub_of_le hj'.le]
    exact Nat.mul_le_mul_right m hd'
  · rw [← Nat.cast_add, Nat.add_sub_of_le hj'.le, Nat.cast_mul, mul_assoc]
    have hjr : (j:ℝ) = b := by exact_mod_cast hj
    rwa [hjr]

/-- Explicit budget independent of the radius R and particular spacings. -/
def budget (c L τ : ℝ) (M₁ : ℕ) : ℕ :=
  ⌈100*L/τ⌉₊ * (M₁ + ⌈8*L/c⌉₊)

/-- Select counts for a left displacement of a and a right displacement of b.
The budget is valid for every admissible pair of distances. -/
theorem first_moment {c L τ R a b : ℝ} (M₁ : ℕ)
    (hc : 0 < c) (hτ : 0 < τ) (hR : 0 < R)
    (ha : c*R/2 ≤ a) (hb : c*R/2 ≤ b)
    (ha' : a ≤ L*R) (hb' : b ≤ L*R) :
    ∃ j k : ℕ, 0 < j ∧ 0 < k ∧ M₁ ≤ j+k ∧ j+k ≤ budget c L τ M₁ ∧
      |(k:ℝ)*b-(j:ℝ)*a| ≤ τ*R/20 := by
  have ha0 : 0 < a := (by positivity : 0 < c*R/2).trans_le ha
  have hb0 : 0 < b := (by positivity : 0 < c*R/2).trans_le hb
  have hL : 0 < L := by
    by_contra! nh
    linarith only [ha0, ha', mul_nonpos_of_nonpos_of_nonneg nh hR.le]
  let Q := ⌈100*L/τ⌉₊
  let m := M₁ + ⌈8*L/c⌉₊
  have hQ : 0 < Q := Nat.ceil_pos.mpr (by positivity)
  have hlo : 8*L/c ≤ (m:ℝ) := by
    unfold m
    rw [Nat.cast_add]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_left (by positivity))
  have hml := (div_le_iff₀ hc).mp hlo
  have hmin (z : ℝ) (hz : c*R/2 ≤ z) : 2 ≤ (m:ℝ)*(z/(a+b)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hml hR.le,
      mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg m : (0:ℝ)≤m),ha',hb']
  have hcomp : 1 - b/(a+b) = a/(a+b) := by field_simp
  have hm := hmin a ha
  rw [← hcomp] at hm
  obtain ⟨j,k,hj,hk,hlo',hhi',hjk⟩ := positive_counts hQ (hmin b hb) hm
  refine ⟨j,k,hj,hk, (Nat.le_add_right _ _).trans hlo',hhi',?_⟩
  have hp : 0 < a+b := by positivity
  have hform : ((j:ℝ)+(k:ℝ))*(b/(a+b))-j = (k*b-j*a)/(a+b) := by
    field_simp
    ring
  rw [hform,abs_div,abs_of_pos hp] at hjk
  refine ((div_le_iff₀ hp).mp hjk.le).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0:ℝ)<Q)]
  have hbig : 100*L/τ ≤ (Q:ℝ) := Nat.le_ceil _
  have hsize := (div_le_iff₀ hτ).mp hbig
  linarith only [mul_le_mul_of_nonneg_right hsize hR.le,ha',hb',ha0]

end RealSplit

end

/-!
# Logarithmic curvature for transfers

For a test at distance D from a source, a is the distance in the direction
of the test and b the distance in the opposite direction. Strict inequality
a < D excludes the singularity of the logarithm. The multiplicative form
below includes the singular endpoint by direct evaluation.
-/

noncomputable section
namespace RealSplit
open Real
variable {D a b B τ R c C L G : ℝ} {j k : ℕ}

/-- The two receivers take 2j and 2k units of signed count. -/
def change (a b D : ℝ) (j k : ℕ) : ℝ :=
  2*(j:ℝ)*log ((D-a)/D) + 2*(k:ℝ)*log ((D+b)/D)

/-- The log estimate on the side nearer the test. -/
theorem toward {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    2*log (1-x) ≤ -2*x-x^2 := by
  rcases hx.eq_or_lt with he|hx
  · rw [←he]; norm_num
  have hp : 0 < 1-x := sub_pos.mpr hu
  have hq : 0 < 2-x := by linarith
  have h := le_log_one_add_of_nonneg (show 0 ≤ x/(1-x) by positivity)
  have he : 1+x/(1-x)=(1-x)⁻¹ := by field_simp
  have he' : 2*(x/(1-x))/(x/(1-x)+2)=2*x/(2-x) := by field_simp; ring
  rw [he,he',log_inv] at h
  have h' : x+x^2/2 ≤ 2*x/(2-x) := by
    rw [le_div_iff₀ hq]
    linarith only [show 0 ≤ x^3 by positivity]
  linarith only [h,h']

/-- A stronger remainder than the Taylor bound on the opposite side. -/
theorem away {x : ℝ} (hx : 0 ≤ x) :
    2*log (1+x) ≤ 2*x-x^2/(1+x) := by
  have hp : 0 < 1+x := by positivity
  have h := self_le_sinh_iff.mpr (log_nonneg (show 1 ≤ 1+x by linarith))
  rw [sinh_eq,exp_neg,exp_log hp] at h
  have he : 2*x-x^2/(1+x) = 1+x-(1+x)⁻¹ := by field_simp; ring
  rw [he]
  linarith only [h]

theorem one_way (ha : 0 ≤ a) (hD : a < D) (j : ℕ) :
    2*(j:ℝ)*log ((D-a)/D) ≤ -2*(j:ℝ)*a/D := by
  have hp : 0 < D := ha.trans_lt hD
  have h := log_le_sub_one_of_pos (div_pos (sub_pos.mpr hD) hp)
  calc
    _ ≤ 2*(j:ℝ)*((D-a)/D-1) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

theorem toward_bound (ha : 0 ≤ a) (hD : a < D) (hB : 0 ≤ B) :
    2*log ((D-a)/D) ≤ -2*a/D-a^2/(D+B)^2 := by
  have hp : 0 < D := ha.trans_lt hD
  have h := toward (div_nonneg ha hp.le) ((div_lt_one hp).mpr hD)
  rw [show (D-a)/D = 1-a/D by rw [sub_div, div_self hp.ne']]
  rw [div_pow] at h
  rw [mul_div_assoc]
  exact h.trans (sub_le_sub_left
    (div_le_div_of_nonneg_left (sq_nonneg a) (by positivity)
      (pow_le_pow_left₀ hp.le (le_add_of_nonneg_right hB) 2)) _)

theorem away_bound (hb : 0 ≤ b) (hD : 0 < D) (hB : b ≤ B) :
    2*log ((D+b)/D) ≤ 2*b/D-b^2/(D+B)^2 := by
  have h := away (div_nonneg hb hD.le)
  have he : (b/D)^2 / (1+b/D) = b^2/(D*(D+b)) := by field_simp; ring
  rw [he] at h
  rw [show (D+b)/D = 1+b/D by rw [add_div,div_self hD.ne'],mul_div_assoc]
  have hh : D*(D+b) ≤ (D+B)^2 := by
    rw [sq]
    exact mul_le_mul (le_add_of_nonneg_right (hb.trans hB)) (by linarith)
      (by positivity) (by linarith)
  exact h.trans (sub_le_sub_left
    (div_le_div_of_nonneg_left (sq_nonneg b) (by positivity) hh) _)

/-- The signed first moment is retained. Its sign can matter for far tests. -/
theorem curvature_signed (ha : 0 ≤ a) (hD : a < D) (hb : 0 ≤ b) (hB : b ≤ B)
    (j k : ℕ) :
    change a b D j k ≤ 2*((k:ℝ)*b-(j:ℝ)*a)/D -
      ((j:ℝ)*a^2+(k:ℝ)*b^2)/(D+B)^2 := by
  have h₁ := mul_le_mul_of_nonneg_left (toward_bound ha hD (hb.trans hB))
    (Nat.cast_nonneg j : (0:ℝ) ≤ j)
  have h₂ := mul_le_mul_of_nonneg_left (away_bound hb (ha.trans_lt hD) hB)
    (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  unfold change
  convert add_le_add h₁ h₂ using 1 <;> ring

/-- Equation on curvature, with the paper's error coefficient. -/
theorem curvature (ha : 0 ≤ a) (hD : a < D) (hb : 0 ≤ b) (hB : b ≤ L*R)
    (hm : |(k:ℝ)*b-(j:ℝ)*a| ≤ τ*R/20) :
    change a b D j k ≤ τ*R/(10*D)-((j:ℝ)*a^2+(k:ℝ)*b^2)/(D+L*R)^2 := by
  refine (curvature_signed ha hD hb hB j k).trans ((sub_le_sub_iff_right _).mpr ?_)
  have hp : 0 < D := ha.trans_lt hD
  have h1 := (abs_le.mp hm).2
  rw [div_le_div_iff₀ hp (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h1 hp.le]

/-- The gain is uniform on all near tests. This formulation uses squared
inequalities and avoids imposing any new ceilings on the target count. -/
theorem near_gain (hc : 0 < c) (hR : 0 < R)
    (ha : c*R/2 ≤ a) (hb : c*R/2 ≤ b) (hB : b ≤ L*R)
    (hτ : τ ≤ c) (hD : a < D) (hC : D ≤ C*R)
    (hm : |(k:ℝ)*b-(j:ℝ)*a| ≤ τ*R/20)
    (hG : 0 ≤ G)
    (hsize : 4*(G+1)*(C+L)^2 ≤ ((j:ℝ)+(k:ℝ))*c^2) :
    change a b D j k ≤ -G := by
  have hq : 0 < c*R/2 := by positivity
  have ha0 := hq.trans_le ha
  have hb0 := hq.trans_le hb
  have hp : 0 < D := ha0.trans hD
  have hf : τ*R/(10*D) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hτ hR.le,ha,hD,hp]
  have ht : 0 < D + L*R := by linarith only [hp,hB,hb0]
  have hg : G+1 ≤ ((j:ℝ)*a^2+(k:ℝ)*b^2)/(D+L*R)^2 := by
    rw [le_div_iff₀ (pow_pos ht 2)]
    have hsum : D + L*R ≤ (C+L)*R := by linarith only [hC]
    calc
      _ ≤ (G+1)*((C+L)*R)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hsum 2) (by positivity)
      _ ≤ ((j:ℝ)+(k:ℝ))*(c*R/2)^2 := by
        linarith only [mul_le_mul_of_nonneg_right hsize (sq_nonneg R)]
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le ha 2) (by positivity))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hb 2) (by positivity))
  linarith only [curvature ha0.le hD hb0.le hB hm,hf,hg]

end RealSplit
end


/-!
# A single bounded pair of multiplicities for both exterior rays

The inputs a,b are positive displacements to the left and to the right.
The sign convention in change uses the nearer receiver first.
-/

noncomputable section
namespace RealSplit
open Real
variable {D a b B τ R c C L G : ℝ} {j k : ℕ}

/-- An explicit sufficient lower bound on the total number moved. -/
def minimumCount (G C L c : ℝ) : ℕ :=
  ⌈4*(G+1)*(C+L)^2/c^2⌉₊

/-- Exponentiating the signed log change gives the ratio of products.
Using this form includes the endpoint D = a, where one factor vanishes. -/
def ratio (a b D : ℝ) (j k : ℕ) : ℝ :=
  ((D-a)/D)^(2*j) * ((D+b)/D)^(2*k)

theorem change_exp (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : a < D) (j k : ℕ) :
    exp (change a b D j k) = ratio a b D j k := by
  have hp : 0 < D := ha.trans_lt hD
  have h₁ := div_pos (sub_pos.mpr hD) hp
  have h₂ := div_pos (add_pos_of_pos_of_nonneg hp hb) hp
  unfold change ratio
  rw [exp_add]
  have hpow (x : ℝ) (hx : 0 < x) (m : ℕ) :
      exp (2*(m:ℝ)*log x) = x^(2*m) := by
    rw [show 2*(m:ℝ) = ((2*m:ℕ) : ℝ) by simp, ← log_pow, exp_log (pow_pos hx _)]
  rw [hpow _ h₁,hpow _ h₂]

theorem ratio_bound (ha : 0 ≤ a) (hb : 0 ≤ b) (hj : 0 < j) (hD : a ≤ D)
    (hB : b ≤ L*R) (hm : |(k:ℝ)*b-(j:ℝ)*a| ≤ τ*R/20) :
    ratio a b D j k ≤ exp (τ*R/(10*D)-((j:ℝ)*a^2+(k:ℝ)*b^2)/(D+L*R)^2) := by
  rcases hD.eq_or_lt with he|hlt
  · rw [← he]
    have hz : 2*j ≠ 0 := by positivity
    simpa [ratio,hz] using
      (exp_pos (τ*R/(10*a)-((j:ℝ)*a^2+(k:ℝ)*b^2)/(a+L*R)^2)).le
  · rw [← change_exp ha hb hlt]
    exact exp_le_exp.mpr (curvature ha hlt hb hB hm)

theorem ratio_gain (hc : 0 < c) (hR : 0 < R)
    (ha : c*R/2 ≤ a) (hb : c*R/2 ≤ b) (hB : b ≤ L*R)
    (hτ : τ ≤ c) (hD : a ≤ D) (hC : D ≤ C*R)
    (hm : |(k:ℝ)*b-(j:ℝ)*a| ≤ τ*R/20)
    (hG : 0 ≤ G) (hj : 0 < j)
    (hsize : minimumCount G C L c ≤ j+k) :
    ratio a b D j k ≤ exp (-G) := by
  rcases hD.eq_or_lt with he|hlt
  · rw [← he]
    have hz : 2*j ≠ 0 := by positivity
    simpa [ratio,hz] using (exp_pos (-G)).le
  have hq : 0 < c*R/2 := by positivity
  rw [← change_exp (hq.le.trans ha) (hq.le.trans hb) hlt,exp_le_exp]
  apply near_gain hc hR ha hb hB hτ hlt hC hm hG
  have hs := (Nat.le_ceil (4*(G+1)*(C+L)^2/c^2)).trans
    (Nat.cast_le.mpr hsize : (minimumCount G C L c:ℝ) ≤ ((j+k:ℕ):ℝ))
  rw [Nat.cast_add] at hs
  exact (div_le_iff₀ (by positivity : 0 < c^2)).mp hs

/-- Both the global bound and the decrease on the chosen neighborhood. -/
def Controls (a b : ℝ) (j k : ℕ) (L R C τ G : ℝ) : Prop :=
  ∀ D : ℝ, a ≤ D →
    ratio a b D j k ≤ exp (τ*R/(10*D)-((j:ℝ)*a^2+(k:ℝ)*b^2)/(D+L*R)^2) ∧
    (D ≤ C*R → ratio a b D j k ≤ exp (-G))

/-- Simultaneous choice for both rays. The integer budget is independent
of R and of the two particular receiver spacings. -/
theorem two_rays (hc : 0 < c) (hτ : 0 < τ) (ht : τ ≤ c) (hR : 0 < R)
    (ha : c*R/2 ≤ a) (hb : c*R/2 ≤ b)
    (ha' : a ≤ L*R) (hb' : b ≤ L*R) (hG : 0 ≤ G) (C : ℝ) :
    ∃ j k : ℕ, 0 < j ∧ 0 < k ∧ minimumCount G C L c ≤ j+k ∧
      j+k ≤ budget c L τ (minimumCount G C L c) ∧
      |(k:ℝ)*b-(j:ℝ)*a| ≤ τ*R/20 ∧
      Controls a b j k L R C τ G ∧ Controls b a k j L R C τ G := by
  obtain ⟨j,k,hj,hk,hlo,hhi,hm⟩ :=
    first_moment (minimumCount G C L c) hc hτ hR ha hb ha' hb'
  have hq : 0 < c*R/2 := by positivity
  have hm' : |(j:ℝ)*a-(k:ℝ)*b| ≤ τ*R/20 := by rwa [abs_sub_comm]
  refine ⟨j,k,hj,hk,hlo,hhi,hm,?_,?_⟩
  · intro D hD
    exact ⟨ratio_bound (hq.le.trans ha) (hq.le.trans hb) hj hD hb' hm,
      fun hC => ratio_gain hc hR ha hb hb' ht hD hC hm hG hj hlo⟩
  · intro D hD
    exact ⟨ratio_bound (hq.le.trans hb) (hq.le.trans ha) hk hD ha' hm',
      fun hC => ratio_gain hc hR hb ha ha' ht hD hC hm' hG hk (by rwa [Nat.add_comm])⟩

end RealSplit
end

/-!
# From a signed strip estimate to the cost of two factors

Real zeros are indexed, so multiplicity requires no extra convention.
The projection condition holds for the interval and every compact set
whose real projection is that interval and whose heights have modulus
at most one. The same signed comparison works for all these sets.
-/

noncomputable section
namespace RealSplit
open Real Finset

variable {ι : Type*}

/-- Modulus of the monic root product for one list of occurrences. -/
def amplitude (t : ι → ℝ) (A : Finset ι) (z : ℂ) : ℝ :=
  ∏ i ∈ A, ‖z - (t i : ℂ)‖

/-- Difference of the two signed sums of logarithms. -/
def signedLog (t : ι → ℝ) (A B : Finset ι) (z : ℂ) : ℝ :=
  (∑ i ∈ A, log ‖z - (t i : ℂ)‖) - ∑ i ∈ B, log ‖z - (t i : ℂ)‖

/-- A real fiber at a nonnegative height. -/
def fiber (x v : ℝ) : ℂ := ⟨x,v⟩

def peak (E : Set ℂ) (f : ℂ → ℝ) : ℝ := sSup (f '' E)

theorem peak_at {E : Set ℂ} {f : ℂ → ℝ} (hE : IsCompact E)
    (hne : E.Nonempty) (hf : Continuous f) :
    ∃ z ∈ E, peak E f = f z ∧ ∀ u ∈ E, f u ≤ f z := by
  obtain ⟨z,hz,hm⟩ := hE.exists_isMaxOn hne hf.continuousOn
  have hg : IsGreatest (f '' E) (f z) := by
    refine ⟨⟨z,hz,rfl⟩, ?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact hm hu
  exact ⟨z,hz,hg.csSup_eq,fun _ hu => hm hu⟩

theorem amplitude_continuous (t : ι → ℝ) (A : Finset ι) :
    Continuous (amplitude t A) := by
  unfold amplitude
  fun_prop

theorem amplitude_nonneg (t : ι → ℝ) (A : Finset ι) (z : ℂ) :
    0 ≤ amplitude t A z :=
  Finset.prod_nonneg (fun _ _ => norm_nonneg _)

theorem amplitude_pos (t : ι → ℝ) (A : Finset ι) {z : ℂ} (hz : 0 < z.im) :
    0 < amplitude t A z := by
  apply Finset.prod_pos
  intro i _
  have h := Complex.abs_im_le_norm (z - (t i : ℂ))
  rw [Complex.sub_im, Complex.ofReal_im,sub_zero,abs_of_pos hz] at h
  exact hz.trans_le h

/-- Fiber monotonicity applies also if a starting value is zero. -/
theorem lift_le (t : ι → ℝ) (A : Finset ι) {z : ℂ} {v : ℝ} (hv : |z.im| ≤ v) :
    amplitude t A z ≤ amplitude t A (fiber z.re v) := by
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro i _
  rw [Complex.norm_def,Complex.norm_def]
  apply Real.sqrt_le_sqrt
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
    Complex.ofReal_im,sub_zero,fiber]
  have h := pow_le_pow_left₀ (abs_nonneg z.im) hv 2
  rw [sq_abs] at h
  linarith only [h]

theorem signed_identity (t : ι → ℝ) (A B : Finset ι) {z : ℂ} (hz : 0 < z.im) :
    signedLog t A B z = log (amplitude t A z) - log (amplitude t B z) := by
  have hn (i : ι) : ‖z - (t i : ℂ)‖ ≠ 0 := by
    have h := Complex.abs_im_le_norm (z - (t i : ℂ))
    rw [Complex.sub_im,Complex.ofReal_im,sub_zero,abs_of_pos hz] at h
    exact (hz.trans_le h).ne'
  unfold signedLog amplitude
  rw [Real.log_prod _ _ (fun i _ => hn i),Real.log_prod _ _ (fun i _ => hn i)]

/-- Separate maxima cost half the signed oscillation, in addition to
the factor exp 1 used to define the probes. -/
theorem two_tests {a b c d M U V : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hM : 0 < M) (hab : a*b ≤ exp 1*M) (hcd : c*d ≤ exp 1*M)
    (hu : log a-log b ≤ U) (hv : V ≤ log c-log d) :
    a*d ≤ exp (1+(U-V)/2)*M := by
  have h₁ := log_le_log (mul_pos ha hb) hab
  have h₂ := log_le_log (mul_pos hc hd) hcd
  rw [log_mul ha.ne' hb.ne',log_mul (exp_pos _).ne' hM.ne',log_exp] at h₁
  rw [log_mul hc.ne' hd.ne',log_mul (exp_pos _).ne' hM.ne',log_exp] at h₂
  rw [← log_le_log_iff (mul_pos ha hd) (mul_pos (exp_pos _) hM),
    log_mul ha.ne' hd.ne',log_mul (exp_pos _).ne' hM.ne',log_exp]
  linarith only [h₁,h₂,hu,hv]

/-- Project a compact test set onto the interval. -/
structure Projects (E : Set ℂ) : Prop where
  compact : IsCompact E
  strip : ∀ z ∈ E, |z.re| ≤ 1 ∧ |z.im| ≤ 1
  onto : ∀ x : ℝ, |x| ≤ 1 → ∃ z ∈ E, z.re = x

/-- A signed estimate on the lifted strip. The height need not be optimal.
The full product bound is only required at the lower edge H. -/
structure Strip (t : ι → ℝ) (A B : Finset ι) (H : ℝ → ℝ) (M U V : ℝ) : Prop where
  positive : 0 < M
  height : ∀ x : ℝ, |x| ≤ 1 → 0 < H x ∧ H x ≤ 1
  onEdge : ∀ x : ℝ, |x| ≤ 1 →
    amplitude t A (fiber x (H x)) * amplitude t B (fiber x (H x)) ≤ exp 1*M
  signed : ∀ x : ℝ, |x| ≤ 1 → ∀ v, H x ≤ v → v ≤ 1 →
    V ≤ signedLog t A B (fiber x v) ∧ signedLog t A B (fiber x v) ≤ U

theorem strip_to_peaks {t : ι → ℝ} {A B : Finset ι} {E : Set ℂ}
    {H : ℝ → ℝ} {M U V : ℝ} (he : Projects E)
    (h : Strip t A B H M U V)
    (hI : ∃ x : ℝ, |x| ≤ 1 ∧ amplitude t A (fiber x 0)*amplitude t B (fiber x 0) = M) :
    peak E (amplitude t A)*peak E (amplitude t B) ≤
      exp (1+(U-V)/2)*peak E (fun z => amplitude t A z*amplitude t B z) := by
  obtain ⟨x,hx,hmax⟩ := hI
  obtain ⟨z,hz,hre⟩ := he.onto x hx
  have hne : E.Nonempty := ⟨z,hz⟩
  let P := fun w => amplitude t A w*amplitude t B w
  obtain ⟨w,_,hp,hpmax⟩ := peak_at he.compact hne
    ((amplitude_continuous t A).mul (amplitude_continuous t B))
  have htotal : M ≤ P w := by
    rw [← hmax]
    apply le_trans _ (hpmax z hz)
    have hza (S : Finset ι) : amplitude t S (fiber x 0) ≤ amplitude t S z := by
      have h1 := lift_le t S (z := fiber x 0) (v := |z.im|) (by simp [fiber])
      have heq : amplitude t S (fiber x |z.im|) = amplitude t S z := by
        apply Finset.prod_congr rfl
        intro i _
        rw [Complex.norm_def,Complex.norm_def]
        simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
          Complex.ofReal_im,sub_zero,fiber,hre,← sq,sq_abs]
      exact h1.trans_eq heq
    exact mul_le_mul (hza A) (hza B) (amplitude_nonneg _ _ _) (amplitude_nonneg _ _ _)
  have hw : 0 < P w := h.positive.trans_le htotal
  have huge : 1 ≤ exp 1 := by exact one_le_exp_iff.mpr (by norm_num)
  have hbound (q : ℂ) (hq : q ∈ E) :
      ∃ u : ℂ, 0 < u.im ∧ amplitude t A q ≤ amplitude t A u ∧
        amplitude t B q ≤ amplitude t B u ∧ P u ≤ exp 1 * P w ∧
        V ≤ log (amplitude t A u)-log (amplitude t B u) ∧
        log (amplitude t A u)-log (amplitude t B u) ≤ U := by
    obtain ⟨hqx,hqy⟩ := he.strip q hq
    obtain ⟨h0,h1⟩ := h.height q.re hqx
    let v := max (H q.re) |q.im|
    have hv : H q.re ≤ v := le_max_left _ _
    have hv' : |q.im| ≤ v := le_max_right _ _
    have hv1 : v ≤ 1 := max_le h1 hqy
    have hs := h.signed q.re hqx v hv hv1
    let u := fiber q.re v
    have hu : 0 < u.im := h0.trans_le hv
    rw [signed_identity t A B hu] at hs
    refine ⟨u,hu,lift_le t A hv',lift_le t B hv',?_,hs⟩
    by_cases hlow : |q.im| ≤ H q.re
    · have hvq : v = H q.re := max_eq_left hlow
      change P (fiber q.re v) ≤ _
      rw [hvq]
      exact (h.onEdge q.re hqx).trans (mul_le_mul_of_nonneg_left htotal (exp_pos _).le)
    · have hvq : v = |q.im| := max_eq_right (le_of_not_ge hlow)
      have hval (S : Finset ι) : amplitude t S u = amplitude t S q := by
        apply Finset.prod_congr rfl
        intro i _
        rw [Complex.norm_def,Complex.norm_def]
        simp only [u,fiber,hvq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
          Complex.ofReal_re,Complex.ofReal_im,sub_zero,← sq,sq_abs]
      change amplitude t A u * amplitude t B u ≤ _
      rw [hval,hval]
      exact (hpmax q hq).trans (le_mul_of_one_le_left hw.le huge)
  obtain ⟨a,ha,ha'⟩ := peak_at he.compact hne (amplitude_continuous t A)
  obtain ⟨b,hb,hb'⟩ := peak_at he.compact hne (amplitude_continuous t B)
  obtain ⟨u,hu,hua,_,hup,_,hU⟩ := hbound a ha
  obtain ⟨v,hv,_,hvb,hvp,hV,_⟩ := hbound b hb
  rw [ha'.1,hb'.1,hp]
  exact (mul_le_mul hua hvb (amplitude_nonneg _ _ _) (amplitude_nonneg _ _ _)).trans
    (two_tests (amplitude_pos _ _ hu) (amplitude_pos _ _ hu)
      (amplitude_pos _ _ hv) (amplitude_pos _ _ hv) hw hup hvp hU hV)

end RealSplit
end
