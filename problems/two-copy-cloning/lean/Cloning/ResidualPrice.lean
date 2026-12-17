import Cloning.Disk
import Cloning.BranchMass
import Cloning.Variational

/-! # Residuals sorted by the direction of recipient changes

The integer expansion, absorption of dressed words into local responses
and passage to limits are outside this module. -/

namespace Cloning.Game.Triangle
open Matrix
open scoped InnerProductSpace
noncomputable section

variable {I : Type*} [Fintype I]

private lemma movePair {P : Mat I} (hp : projection P) (x y : I → ℂ) :
    pairing (P *ᵥ x) y = pairing x (P *ᵥ y) := by
  rw [pairing,pairing,star_mulVec,hp.1,dotProduct_mulVec]

theorem rangePrice {P Q : Mat I} {x y : I → ℂ} {k : ℝ}
    (hp : projection P) (hq : projection Q)
    (hx : P *ᵥ x = x) (hy : Q *ᵥ y = y)
    (hk : 0 ≤ k) (h : P * Q * P = k • P) :
    ‖pairing x y‖^2 ≤ k * ‖pairing x x‖ * ‖pairing y y‖ := by
  let f := (WithLp.equiv 2 (I → ℂ)).symm
  have pair (u v : I → ℂ) : inner (𝕜 := ℂ) (f u) (f v) = pairing u v := by
    rw [pairing,dotProduct_comm]
    exact EuclideanSpace.inner_piLp_equiv_symm _ _
  have sq (u : I → ℂ) : ‖pairing u u‖ = ‖f u‖^2 := by
    rw [← pair, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)]
  have ix : pairing (Q *ᵥ x) (Q *ᵥ x) = k • pairing x x := by
    calc
      _ = pairing x (Q *ᵥ x) := by rw [movePair hq, mulVec_mulVec, hq.2]
      _ = pairing x ((P*Q*P) *ᵥ x) := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, hx, ← movePair hp, hx]
      _ = _ := by rw [h, smul_mulVec_assoc, hx, pairing, pairing, dotProduct_smul]
  have iy : pairing (Q *ᵥ x) y = pairing x y := by rw [movePair hq,hy]
  calc
    _ ≤ (‖f (Q *ᵥ x)‖ * ‖f y‖)^2 := by
      rw [← iy, ← pair]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _
    _ = _ := by
      rw [mul_pow, ← sq, ← sq, ix, norm_smul, Real.norm_of_nonneg hk]

/-- Use only the positions in which the first question requests Alice and
the second requests Bob. The direction can be reversed by swapping inputs. -/
theorem directedOverlap {n m : ℕ} {A : X → Mat (Player n)} {B : X → Mat (Player m)}
    (ha : ∀ j, reversible (A j)) (hb : ∀ j, reversible (B j))
    (i j : X) (u v : Bool)
    (i1 : u = true → i.1 = 0) (i2 : v = true → i.2 = 0)
    (j1 : u = true → j.1 = 1) (j2 : v = true → j.2 = 1)
    (x y : World n m → ℂ) (hx : event A B i *ᵥ x = x) (hy : event A B j *ᵥ y = y) :
    ‖pairing x y‖^2 ≤ overlapCost u v * ‖pairing x x‖ * ‖pairing y y‖ := by
  let W := both (A i) (B j)
  have hw : reversible W := joint_unitary (ha i) (hb j)
  let L := pullback W (portion 0 u v)
  let R := pullback W (portion 1 u v)
  have l : projection L := pull_proj hw (portion_proj _ _ _)
  have r : projection R := pull_proj hw (portion_proj _ _ _)
  have il : event A B i * L = event A B i := by
    have g : L = pullback (both (A i) (B i)) (portion 0 u v) := by
      unfold L W
      rw [disregard_b (hb j),disregard_b (hb i)]
    rw [g,event,pull_mul (joint_unitary (ha i) (hb i)),absorb i1 i2]
  have jr : event A B j * R = event A B j := by
    have g : R = pullback (both (A j) (B j)) (portion 1 u v) := by
      unfold R W
      rw [disregard_a (ha i),disregard_a (ha j)]
    rw [g,event,pull_mul (joint_unitary (ha j) (hb j)),absorb j1 j2]
  have li := congrArg Matrix.conjTranspose il
  have rj := congrArg Matrix.conjTranspose jr
  rw [conjTranspose_mul,l.1,(event_projection ha hb i).1] at li
  rw [conjTranspose_mul,r.1,(event_projection ha hb j).1] at rj
  have lx : L *ᵥ x = x := by
    have a := congrArg (fun C => C *ᵥ x) li
    simpa only [← mulVec_mulVec,hx] using a
  have ry : R *ᵥ y = y := by
    have a := congrArg (fun C => C *ᵥ y) rj
    simpa only [← mulVec_mulVec,hy] using a
  apply rangePrice l r lx ry
  · cases u <;> cases v <;> norm_num [overlapCost]
  · unfold L R
    rw [pull_mul hw, pull_mul hw, portion_product, pullback, pullback,
      Matrix.mul_smul, Matrix.smul_mul]

theorem mixedSquareCost (u v : Bool) (hy : v = true → ((0,1) : X).2 = 0) :
    1/4 ≤ overlapCost u v := by
  have h : v = false := by
    cases v
    · rfl
    · have := hy rfl
      exact False.elim ((by decide : ((0,1) : X).2 ≠ 0) this)
  rw [h]
  cases u <;> norm_num [overlapCost]

private lemma priceCross {d M : Mat I} {k : ℝ} (hd : density d)
    (hh : Mᴴ = M) (he : M * d = k • d) (C : Mat I) :
    cross d C M = 2 * k * avg d C := by
  have h : d * M = k • d := by
    simpa only [conjTranspose_mul, conjTranspose_smul, star_trivial, hh, hd.1.1] using
      congrArg Matrix.conjTranspose he
  have ha : avg d (C*M) = k * avg d C := by
    rw [avg, Matrix.mul_assoc, he, Matrix.mul_smul, ← Matrix.smul_mul, ← avg, avg_scale]
  have hb : avg d (M*C) = k * avg d C := by
    rw [avg, Matrix.trace_mul_cycle, h, Matrix.smul_mul, trace_smul, trace_mul_comm, Complex.real_smul]
    simp [avg]
  rw [cross, avg_add, ha, hb]
  ring

theorem mixedShareScalar {s a b : ℝ} (hs : 5198388/1000000 ≤ s) (hb : 0 ≤ b)
    (hi : s*b ≤ 4*(887/1000)*b + 2*(189500/178923)*a) :
    12500*b ≤ 7026*(a+b) := by
  linarith only [hi, hb, mul_le_mul_of_nonneg_right hs hb]

theorem mixedShare {d E F R S P Q U V : Mat I} {k : ℝ}
    (hd : density d) (e : Data E R S P Q) (f : Data F R S U V)
    (hk : 5198388/1000000 ≤ 4*(k-1)) (he : (E+R+S+F)*d = k • d) :
    12500*(avg d R + avg d S) ≤
      7026*(avg d E + avg d F + (avg d R + avg d S)) := by
  have hh : (E+R+S+F)ᴴ = E+R+S+F := by
    simp only [conjTranspose_add,e.he.1,e.hr.1,e.hs.1,f.he.1]
  have v := priceCross hd hh he (R+S)
  have a := compare hd e (a:=887/1000) (b:=887/1000) (c:=189500/178923) (l:=1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := compare hd f (a:=887/1000) (b:=887/1000) (c:=189500/178923) (l:=1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply mixedShareScalar hk (add_nonneg (diagonal_nonneg hd e.hr) (diagonal_nonneg hd e.hs))
  simp only [cross, Matrix.add_mul, Matrix.mul_add, e.hr.2,e.hs.2,avg_add] at v a b
  linarith only [v,a,b]

theorem gameMixedShare {n m : ℕ} {A : X → Mat (Player n)} {B : X → Mat (Player m)}
    {d : Mat (World n m)} {k : ℝ} (hd : density d)
    (ha : ∀ i, reversible (A i)) (hb : ∀ i, reversible (B i))
    (hk : 5198388/1000000 ≤ 4*(k-1))
    (he : (event A B (0,0)+event A B (0,1)+event A B (1,0)+event A B (1,1))*d = k • d) :
    let x := avg d (event A B (0,0)) + avg d (event A B (1,1))
    let y := avg d (event A B (0,1)) + avg d (event A B (1,0))
    12500*y ≤ 7026*(x+y) := by
  exact mixedShare hd (endpoint ha hb 0 1 (by decide)).exchange
    (endpoint ha hb 1 0 (by decide)) hk he

end
end Cloning.Game.Triangle

namespace Cloning.Variational
noncomputable section
open scoped RealInnerProductSpace

/-- Coefficients for a pair consisting of one endpoint and one mixed branch. -/
theorem neighborPrice (a b : ℝ) :
    a*b/2 ≤ 17/60*a^2 + 15/68*b^2 := by
  linarith only [sq_nonneg (17*a-15*b)]

theorem overlapRatio (a b c u s : ℝ)
    (ht : a+b=1/2) (hm : b ≤ 3513/12500) (hs : 5198388/1000000 ≤ s)
    (hd : c ≤ a/4) (he : (s/4)*a=2*u+c) :
    51/125*b ≤ u := by
  have ha : 0 ≤ a := by linarith only [ht,hm]
  linarith only [ht,hm,hd,he,mul_le_mul_of_nonneg_right hs ha]

/-- A supporting vector perpendicular to every discarded direction
certifies the lower cost of the mixed increments. -/
theorem inputMargin {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C L M Z V : H) (b q u w A : ℝ)
    (hb : 1/4 ≤ b) (hq : q ≤ 3249/2500) (hu : 51/125*b ≤ u)
    (acc : ‖b • C + (b*q) • L + u • M + w • Z‖^2 ≤ b*A)
    (eqn : ⟪V,C⟫ + (3249/2500)*⟪V,L⟫ + (51/125)*⟪V,M⟫ = ‖V‖^2)
    (hz : ⟪V,Z⟫ = 0) (hl : ⟪V,L⟫ ≤ 0) (hm : 0 ≤ ⟪V,M⟫)
    (hn : 92*10^18 ≤ ‖V‖^2) : 23*10^18 ≤ A := by
  have h : 0 < b := by linarith only [hb]
  let y := b • C + (b*q) • L + u • M + w • Z
  have ip : b*‖V‖^2 ≤ ⟪V,y⟫ := by
    have s := mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hq h.le) hl
    have t := mul_le_mul_of_nonneg_right hu hm
    simp only [y, inner_add_right, real_inner_smul_right, hz, mul_zero, add_zero]
    rw [← eqn]
    linarith only [s,t]
  have d := sq_nonneg ‖y-b • V‖
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm V y, norm_smul,
      Real.norm_of_nonneg h.le] at d
  have l : b^2*‖V‖^2 ≤ ‖y‖^2 := by
    linarith only [d,mul_le_mul_of_nonneg_left ip h.le]
  have s : b*‖V‖^2 ≤ A := by
    apply le_of_mul_le_mul_left _ h
    rw [← mul_assoc,← sq]
    exact l.trans acc
  linarith only [s,hb,mul_le_mul_of_nonneg_left hn h.le]

theorem classResidual {ι : Type*} [Fintype ι] (c m : ι → ℝ) (p : ℝ)
    (h : ∀ i, |m i| ≤ p) :
    ∑ i, c i * m i ≤ (∑ i, |c i|)*p := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

def priceResult : ℝ :=
  24433235845659522190276468280757901/42499999609000000000000000000000000

/-- The stronger implication assumes the five bounds on residual classes
and the lower cost in the case above the indicated threshold. -/
theorem priceBound (p a b A Q ee ef mm mn em : ℝ)
    (old : p ≤ result) (ht : a+b=1/2)
    (mix : 519839/100000 ≤ 16*p-4 → b ≤ 3513/12500)
    (cost : 519839/100000 ≤ 16*p-4 → 23*10^18 ≤ A)
    (hs : (23013/10000-4*p)*A ≤ Q)
    (hi : 4*D2*p+4*Q ≤ d0*a+d1*b+ee+ef+mm+mn+em)
    (e : ee ≤ 730698049737579207856*a)
    (f : ef ≤ 184823248664556828620*(a/4))
    (r : mm ≤ 1052708338339804421600*b)
    (s : mn ≤ 218732676792789242524*(b/2))
    (t : em ≤ 739827786642857440944*(17/60*a+15/68*b)) :
    p ≤ priceResult := by
  by_cases h : 519839/100000 ≤ 16*p-4
  · have hx : 0 ≤ 23013/10000-4*p := by
      unfold result at old
      linarith only [old]
    have l := (mul_le_mul_of_nonneg_left (cost h) hx).trans hs
    unfold D2 d0 d1 at hi
    unfold priceResult
    linarith only [hi,ht,mix h,l,e,f,r,s,t]
  · unfold priceResult
    linarith only [h]

theorem priceStrict :
    priceResult < 57489967225/10^11 ∧ priceResult < result := by
  norm_num [priceResult,result]

end
end Cloning.Variational
