import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Real.Pi.Bounds
import Cloning.Pinching
import Mathlib.Tactic.LinearCombination

/-!
# Finite shifts and nonattainment

Scalar estimates, numerical implications and algebraic obstructions.
-/

namespace Cloning.Shifts
noncomputable section

def k (s : ℝ) : ℝ := 2/(s-1)
def b (s μ : ℝ) : ℝ := 2*μ/(s^2-1)
def h (s μ : ℝ) : ℝ := k s-b s μ
def error (s μ c : ℝ) : ℝ :=
  4*k s*(1-c)+2*b s μ*(1-c^2)

theorem coefficients {s μ : ℝ} (hs : 5 ≤ s) (h₀ : 0 ≤ μ) (h₁ : μ ≤ 1) :
    0 ≤ b s μ ∧ b s μ < k s ∧ k s ≤ 1/2 ∧ b s μ ≤ 1/12 := by
  have h₂ : 0 < s^2-1 := by nlinarith
  have h₃ : 0 < s-1 := by linarith
  unfold b k
  refine ⟨by positivity, (div_lt_div_iff₀ h₂ h₃).mpr ?_,
    (div_le_iff₀ h₃).mpr (by linarith), (div_le_iff₀ h₂).mpr (by nlinarith)⟩
  nlinarith [mul_le_mul_of_nonneg_right h₁ h₃.le]

theorem penaltyRatio {s : ℝ} (hs : 5 ≤ s) : k s = (s+1)*b s 1 := by
  have h₁ : 0 < s-1 := by linarith
  have h₂ : 0 < s^2-1 := by nlinarith
  unfold k b
  field_simp
  ring

theorem errorBound {s μ c : ℝ} (hs : 5 ≤ s) (h₀ : 0 ≤ μ) (h₁ : μ ≤ 1)
    (hc : c ≤ 1) : error s μ c ≤ 7/3*(1-c) := by
  obtain ⟨h₂,_,h₃,h₄⟩ := coefficients hs h₀ h₁
  have hk := mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr hc)
  have hb := mul_le_mul_of_nonneg_right h₄ (sub_nonneg.mpr hc)
  unfold error
  linarith only [hk,hb,mul_nonneg h₂ (sq_nonneg (1-c))]

theorem rootDistance {f g : ℝ → ℝ} {a b e : ℝ}
    (hf : Antitone f) (hg : Antitone g) (ha : f a = a) (hb : g b = b)
    (h₀ : f b ≤ g b) (h₁ : g a ≤ f a + e) :
    a ≤ b ∧ b-a ≤ e := by
  have h : a ≤ b := by
    by_contra! bad
    linarith only [ha,hb,h₀,hf bad.le,bad]
  exact ⟨h,by linarith only [ha,hb,h₁,hg h]⟩

theorem normLoss {s e x y z : ℝ} (hs : 5 ≤ s) (ht : z ≤ (x+y)^2+e^2)
    (hu : y^2 ≤ 8*e^2) : 2/5*z ≤ x^2+(s+1)*e^2 := by
  linarith only [ht,hu,sq_nonneg (3*x-2*y),sq_nonneg e,
    mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg e)]

theorem restored {s m e x y z : ℝ} (hs : 5 ≤ s)
    (ht : z ≤ (x+y)^2+e^2) (hu : y^2 ≤ 8*e^2) :
    m - b s 1*x^2 ≤ m+k s*e^2-b s (2/5)*z := by
  have hp := (coefficients hs (show (0:ℝ)≤1 by norm_num) le_rfl).1
  have hr : b s (2/5) = b s 1 * (2/5) := by unfold b; ring
  rw [penaltyRatio hs,hr]
  linarith only [mul_le_mul_of_nonneg_left (normLoss hs ht hu) hp]

theorem evaluatedRows :
    2021^2+180^2 = (2029:ℕ)^2 ∧ 301^2+900^2 = (949:ℕ)^2 := by norm_num

def readScore (p q normSq cost : ℚ) : ℚ :=
  1+4/(p/q-1)+cost/(normSq*(p^2-q^2)*(2029*949)^2)-p/q

theorem fullExample : (1:ℚ)/10000 <
    readScore 32349 6250 11778367955905973535586308415
      141571660607699925222703491708617894635251401391834 ∧
    (4+(32349:ℚ)/6250)/16=57349/100000 := by norm_num [readScore]

theorem noPenaltyExample : (1:ℚ)/10000 <
    readScore 647 125 11804356652520907987768016976
      56761046902543496782787833000072965506785427584 ∧
    (4+(647:ℚ)/125)/16=5735/10000 := by norm_num [readScore]

section Obstruction

variable {R : Type*} [Ring R]

/-- The algebra used after the estimates on sequences of small norms. -/
theorem impossible (zeroCost : R → Prop) (q t d : R)
    (hone : ¬zeroCost 1) (hadd : ∀ x y, zeroCost x → zeroCost y → zeroCost (x+y))
    (hleft : ∀ x y, zeroCost y → zeroCost (x*y))
    (hq : ∀ x, zeroCost x → zeroCost (x*q))
    (hd : ∀ x, zeroCost x → zeroCost (x*d)) (hz : zeroCost (q-t))
    (hiso : t*q=1) (hinv : d*d=1) (hflip : d*(q*t)*d=1-q*t) : False := by
  have h := hq _ hz
  have h₀ : (1-q*t)*q=0 := by rw [sub_mul,one_mul,mul_assoc,hiso,mul_one,sub_self]
  have h₁ : (q*t-1)*((q-t)*q)=1-q*t := by
    rw [sub_mul q t q,hiso,← neg_sub 1 (q*t),neg_mul,mul_sub,← mul_assoc,
      h₀,zero_mul,mul_one,zero_sub,neg_neg]
  have h₂ := hleft (q*t-1) _ h
  rw [h₁] at h₂
  have h₃ := hd _ (hleft d _ h₂)
  rw [mul_sub,mul_one,sub_mul,hinv,hflip,sub_sub_cancel] at h₃
  exact hone (by simpa only [sub_add_cancel] using hadd _ _ h₂ h₃)

end Obstruction
section Quantitative

def eps : ℝ := 1/10^20

def branch (x d : ℝ) : ℝ := 21/10*(d+11/2*x+4*eps)+x+eps

def step (x d q : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ d ∧ d^2 ≤ 7*x+4*eps ∧ q^2 ≤ (branch x d)^2+4*eps

theorem squareLt {x b : ℝ} (hb : 0 < b) (h : x^2 < b^2) : x < b := by
  by_contra! bad
  exact (not_le.mpr h) (pow_le_pow_left₀ hb.le bad 2)

theorem localPropagation {x d q u v w : ℝ} (h : step x d q) (hx : x ≤ u)
    (hu : 0 < v) (hv : 0 < w)
    (ha : 7*u+4*eps < v^2) (hb : (branch u v)^2 + 4*eps < w^2) :
    d < v ∧ q < w := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h
  have hd := squareLt hu (show d^2 < v^2 by linarith only [hx,ha,h₂])
  have ha₀ : 0 ≤ branch x d := by unfold branch eps; positivity
  have hle : branch x d ≤ branch u v := by unfold branch; linarith only [hx,hd]
  have ht := pow_le_pow_left₀ ha₀ hle 2
  exact ⟨hd,squareLt hv (by linarith only [h₃,hb,ht])⟩

theorem propagationFirst {x d q a v r : ℝ} (h : step x d q)
    (he : x^2+v^2 ≤ 6*eps) (ht : a ≤ x+eps) (hr : r ≤ q+a+v) :
    r < 1/10000 := by
  have hx := squareLt (show (0:ℝ)<25/10^11 by norm_num)
    (show x^2 < (25/10^11)^2 from by unfold eps at he; linarith only [he,sq_nonneg v])
  have hv := squareLt (show (0:ℝ)<25/10^11 by norm_num)
    (show v^2 < (25/10^11)^2 from by unfold eps at he; linarith only [he,sq_nonneg x])
  have hk := (localPropagation h hx.le (show (0:ℝ)<42/10^6 by norm_num)
    (show (0:ℝ)<9/10^5 by norm_num) (by norm_num [eps])
    (by norm_num [branch,eps])).2
  unfold eps at ht
  linarith only [hk,hx,hv,ht,hr]

theorem propagationLast {r d q u p : ℝ} (h : step (r/2) d q)
    (hr : r < 1/10000) (ha : u ≤ 2*q) (hb : p^2 ≤ 7*u+4*eps) :
    p+u < 1 := by
  have hk := (localPropagation h (show r/2 ≤ 1/20000 by linarith)
    (show (0:ℝ)<19/1000 by norm_num) (show (0:ℝ)<41/1000 by norm_num)
    (by norm_num [eps]) (by norm_num [branch,eps])).2
  unfold eps at hb
  have hp := squareLt (show (0:ℝ)<76/100 by norm_num)
    (show p^2 < (76/100)^2 from by linarith only [ha,hb,hk])
  linarith only [ha,hk,hp]

theorem strictGap {s u v : ℝ} (hs : 5 ≤ s) (ht : s ≤ 648/125) (hv : v ≤ u)
    (hc : b s (2/5)*eps^2 ≤ 2*(s-u)) :
    1/10^42 < s-v := by
  have hp : 0 < s^2-1 := by nlinarith
  have hl : 2/65 ≤ b s (2/5) := by
    unfold b
    apply (le_div_iff₀ hp).mpr
    nlinarith
  unfold eps at hc
  linarith only [hl,hc,hv]

end Quantitative
section Truncation

open Finset Real

theorem sineRecurrence (x t a : ℝ) :
    a*sin (x-t) + a*sin (x+t) = 2*cos t * (a*sin x) := by
  rw [sin_sub,sin_add]
  ring

theorem adjacent (a : ℕ → ℝ) (n : ℕ) (c : ℝ)
    (h₀ : a 0=0) (hn : a (n+1)=0) (hm : ∑ j ∈ range n, a (j+1)^2 = 1)
    (hr : ∀ j ∈ range n, a j + a (j+2) = 2*c*a (j+1)) :
    ∑ j ∈ range n, a (j+1)*a (j+2) = c := by
  have hx : (∑ j ∈ range n, a (j+1)*a (j+2)) = ∑ j ∈ range n, a j*a (j+1) := by
    have h₁ := sum_range_succ' (fun j => a j*a (j+1)) n
    rw [sum_range_succ] at h₁
    simp only [h₀,hn,zero_mul,mul_zero,add_zero] at h₁
    exact h₁.symm
  have hy : (∑ j ∈ range n, (a j*a (j+1)+a (j+1)*a (j+2))) =
         ∑ j ∈ range n, 2*c*a (j+1)^2 := by
    apply sum_congr rfl
    intro j hj
    linear_combination a (j+1)*hr j hj
  rw [sum_add_distrib,← Finset.mul_sum,hm] at hy
  linarith only [hx,hy]

theorem firstError {x : ℝ} (ha : 0 ≤ x) (hb : x ≤ π/9) :
    7/3*(1-cos x) < 15/100 := by
  have hc : x ≤ 35/100 := by linarith only [hb,Real.pi_lt_d2]
  have hd := pow_le_pow_left₀ ha hc 2
  have he : 1-x^2/2 ≤ cos x := Real.one_sub_sq_div_two_le_cos
  linarith only [hd,he]

theorem treeStarts {n : ℕ} (hn : 8 ≤ n) {f g : ℝ}
    (hg : 517584/100000 < g)
    (hf : g-f ≤ 7/3*(1-Real.cos (π/(n+1)))) : 5 < f := by
  have ht : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hw : π / ((n:ℝ)+1) ≤ π/9 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  linarith only [hg,hf,firstError (by positivity) hw]

end Truncation
section FiniteRank

variable {V H K : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup H] [Module ℝ H] [AddCommGroup K] [Module ℝ K]

/-- In the complementary equation take X to be (1-Π)DL, B to be Z(L')ᵀD',
T to be (L')ᵀ, L to be L', and N to be the negative of the other
injective factor times the invertible bracket. -/
theorem exitEquation
    (X N : V →ₗ[ℝ] H) (T B : K →ₗ[ℝ] V) (L : V →ₗ[ℝ] K)
    (hl : ∀ v, T (L v) = v) (hn : Function.Injective N)
    (he : ∀ y, X (B y) = N (T y)) :
    Function.Injective X ∧ (∀ y, T y = 0 → B y = 0) := by
  have hb : Function.Injective (B.comp L) := by
    intro u v huv
    change B (L u) = B (L v) at huv
    have h := congrArg X huv
    rw [he,he,hl,hl] at h
    exact hn h
  have hs := LinearMap.injective_iff_surjective.mp hb
  have hx : Function.Injective X := by
    intro a b hab
    obtain ⟨u,rfl⟩ := hs a
    obtain ⟨v,rfl⟩ := hs b
    rw [LinearMap.comp_apply,LinearMap.comp_apply,he,he,hl,hl] at hab
    rw [hn hab]
  refine ⟨hx,fun y hy => hx ?_⟩
  rw [he,hy,map_zero,map_zero]

/-- X has image perpendicular to the left occupied space. The
pairing follows by transposition with the inverse Schmidt matrix.
It rules out simultaneous exit equations on a nonzero space. -/
theorem twoExits [Nontrivial V]
    (X N : V →ₗ[ℝ] H) (T B : K →ₗ[ℝ] V) (L : V →ₗ[ℝ] K)
    (X' N' : V →ₗ[ℝ] K) (T' B' : H →ₗ[ℝ] V) (L' : V →ₗ[ℝ] H)
    (hl : ∀ v, T (L v) = v) (hn : Function.Injective N)
    (he : ∀ y, X (B y) = N (T y))
    (hl' : ∀ v, T' (L' v) = v) (hn' : Function.Injective N')
    (he' : ∀ y, X' (B' y) = N' (T' y))
    (ho : ∀ v, T' (X v) = 0)
    (hp : ∀ v, B' (X v) = 0 → X v = 0) : False := by
  have hx := (exitEquation X N T B L hl hn he).1
  have hz := (exitEquation X' N' T' B' L' hl' hn' he').2
  obtain ⟨v,hv⟩ := exists_ne (0:V)
  exact hv (hx (by rw [hp v (hz _ (ho v)),map_zero]))

end FiniteRank

section Pairing

open scoped RealInnerProductSpace

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem exitPairing
    (X L : V →ₗ[ℝ] H) (T : H →ₗ[ℝ] V) (D : H →ₗ[ℝ] H) (Z : V →ₗ[ℝ] V)
    (hz : Function.Injective Z)
    (hl : ∀ v y, ⟪L v,y⟫ = ⟪v,T y⟫)
    (hd : ∀ a b, ⟪D a,b⟫ = ⟪a,D b⟫)
    (hx : ∀ v, X v = D (L v)-L (T (D (L v))))
    (ho : ∀ v, T (X v) = 0) (v : V) (hb : Z (T (D (X v)))=0) :
    X v = 0 := by
  have hb' : T (D (X v))=0 := hz (by rw [hb,map_zero])
  have he : ⟪X v,X v⟫=0 := by
    calc
      _ = ⟪D (L v)-L (T (D (L v))),X v⟫ :=
        congrArg (fun a => ⟪a,X v⟫) (hx v)
      _ = 0 := by rw [inner_sub_left,hd,hl,hl,hb',ho,inner_zero_right,inner_zero_right,sub_zero]
  exact inner_self_eq_zero.mp he

end Pairing

end
end Cloning.Shifts
