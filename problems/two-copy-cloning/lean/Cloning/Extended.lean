import Cloning.Diagonal

/-!
# The augmented variational inequality

The program checks the word expansion, two rotations, signed diagonal
changes and an additional Gram factor. Here the numerical expansion
and the estimates after averaging appear as explicit hypotheses.
-/

namespace Cloning.Game.Triangle
open Matrix
open scoped InnerProductSpace
noncomputable section

variable {I : Type*} [Fintype I]

private lemma extendedCross {d M : Mat I} {k : ℝ} (hd : density d)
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

theorem extendedShareScalar {s a b : ℝ} (hs : 519825/100000 ≤ s) (hb : 0 ≤ b)
    (hi : s*b ≤ 4*(887/1000)*b + 2*(189500/178923)*a) :
    10000*b ≤ 5621*(a+b) := by
  linarith only [hi, hb, mul_le_mul_of_nonneg_right hs hb]

theorem extendedShare {d E F R S P Q U V : Mat I} {k : ℝ}
    (hd : density d) (e : Data E R S P Q) (f : Data F R S U V)
    (hk : 519825/100000 ≤ 4*(k-1)) (he : (E+R+S+F)*d = k • d) :
    10000*(avg d R + avg d S) ≤
      5621*(avg d E + avg d F + (avg d R + avg d S)) := by
  have hh : (E+R+S+F)ᴴ = E+R+S+F := by
    simp only [conjTranspose_add,e.he.1,e.hr.1,e.hs.1,f.he.1]
  have v := extendedCross hd hh he (R+S)
  have a := compare hd e (a:=887/1000) (b:=887/1000) (c:=189500/178923) (l:=1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := compare hd f (a:=887/1000) (b:=887/1000) (c:=189500/178923) (l:=1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply extendedShareScalar hk (add_nonneg (diagonal_nonneg hd e.hr) (diagonal_nonneg hd e.hs))
  simp only [cross, Matrix.add_mul, Matrix.mul_add, e.hr.2,e.hs.2,avg_add] at v a b
  linarith only [v,a,b]

theorem gameExtendedShare {n m : ℕ} {A : X → Mat (Player n)} {B : X → Mat (Player m)}
    {d : Mat (World n m)} {k : ℝ} (hd : density d)
    (ha : ∀ i, reversible (A i)) (hb : ∀ i, reversible (B i))
    (hk : 519825/100000 ≤ 4*(k-1))
    (he : (event A B (0,0)+event A B (0,1)+event A B (1,0)+event A B (1,1))*d = k • d) :
    let x := avg d (event A B (0,0)) + avg d (event A B (1,1))
    let y := avg d (event A B (0,1)) + avg d (event A B (1,0))
    10000*y ≤ 5621*(x+y) := by
  exact extendedShare hd (endpoint ha hb 0 1 (by decide)).exchange
    (endpoint ha hb 1 0 (by decide)) hk he

end
end Cloning.Game.Triangle

namespace Cloning.Variational
noncomputable section
open scoped RealInnerProductSpace

theorem extendedRatio (a b c u s : ℝ)
    (ht : a+b=1/2) (hm : b ≤ 5621/20000) (hs : 519825/100000 ≤ s)
    (hd : c ≤ a/4) (he : (s/4)*a=2*u+c) :
    51/125*b ≤ u := by
  have ha : 0 ≤ a := by linarith only [ht,hm]
  linarith only [ht,hm,hd,he,mul_le_mul_of_nonneg_right hs ha]

/-- A supporting vector perpendicular to every discarded direction
certifies the lower cost of the mixed increments. -/
theorem projectedCost {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C L M Z V : H) (b q u w A K : ℝ)
    (hb : 1/4 ≤ b) (hq : q ≤ 3249/2500) (hu : 51/125*b ≤ u)
    (acc : ‖b • C + (b*q) • L + u • M + w • Z‖^2 ≤ b*A)
    (eqn : ⟪V,C⟫ + (3249/2500)*⟪V,L⟫ + (51/125)*⟪V,M⟫ = ‖V‖^2)
    (hz : ⟪V,Z⟫ = 0) (hl : ⟪V,L⟫ ≤ 0) (hm : 0 ≤ ⟪V,M⟫)
    (hK : 0 ≤ K) (hn : 4*K ≤ ‖V‖^2) : K ≤ A := by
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
  linarith only [s,mul_le_mul_of_nonneg_right hb hK,mul_le_mul_of_nonneg_left hn h.le]

theorem correctionSquare {I J H : Type*} [Fintype I] [Fintype J]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (R : I → H) (G : I → J → ℝ) :
    0 ≤ ∑ i, ∑ j, (∑ k, G i k * G j k) * ⟪R i,R j⟫ := by
  have hz : 0 ≤ ∑ k, ‖∑ i, G i k • R i‖^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, ← mul_assoc] at hz
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm] at hz
  apply hz.trans
  apply le_of_eq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm (R j) (R i)]

theorem emptyWords (a b u e m s : ℝ) (ht : a+b=1/2)
    (h : s*a=2*u+e) (g : s*b=2*u+m) :
    4*u+e+m = s/2 := by
  linarith only [h,g,congrArg (fun z : ℝ => s*z) ht]

def firstBound : ℝ :=
  9198291602438321696399984730561/16000000000000000000000000000000

theorem firstComparison (p a b A Q S : ℝ)
    (ht : a+b=1/2) (hb : b ≤ 9/32)
    (lo : 0 ≤ A) (hi : A ≤ 38601796675418331994250240000)
    (hs : 0 ≤ S) (hq : (23013/10000-4*p)*A ≤ Q)
    (h : 4*10^30*p+4*S+4*Q ≤ 4599107868472580437987410245376*a
        + 4599146738431355060094994150192*b + (9/32)*28566035146107159228752792) :
    p ≤ firstBound := by
  have hlow : 4*p < 23013/10000 := by
    by_contra! bad
    have hprod := mul_nonneg (sub_nonneg.mpr bad) (sub_nonneg.mpr hi)
    linarith only [ht, hb, hs, hq, h, hprod, bad]
  have hp := mul_nonneg (sub_nonneg.mpr hlow.le) lo
  unfold firstBound
  linarith only [ht, hb, hs, hq, h, hp]

theorem firstStrict : firstBound < diagonalResult ∧ 4*firstBound < 23013/10000 := by
  norm_num [firstBound, diagonalResult]

/-- The terms outside the retained set may overlap the new Gram expansion.
The triangle inequality charges these terms separately. -/
theorem splitResidual {I : Type*} [Fintype I] (large small gram m : I → ℝ)
    (p : ℝ) (hm : ∀ i, |m i| ≤ p) :
    (∑ i, (large i + small i) * m i) + (∑ i, gram i * m i) ≤
      ((∑ i, |large i + gram i|) + (∑ i, |small i|))*p := by
  rw [add_mul]
  have hs := add_le_add (classResidual (fun i => large i + gram i) m p hm)
    (classResidual small m p hm)
  apply le_trans _ hs
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact le_of_eq (Finset.sum_congr rfl fun _ _ => by ring)

/-- Remove an arbitrary signed multiple of the three off-diagonal empty words. -/
theorem cancellation (a b u e m s k r : ℝ) (ht : a+b=1/2)
    (h : s*a=2*u+e) (g : s*b=2*u+m) :
    r = (r-k*(4*u+e+m))+k*s/2 := by
  rw [emptyWords a b u e m s ht h g]
  ring

def extendedResult : ℝ :=
  23455574688169176559657078543720157483/40799997503040000000000000000000000000

theorem extendedBound (p a b A Q S Z u e m ee ef mm mn em : ℝ)
    (old : p ≤ diagonalResult) (ht : a+b=1/2)
    (mix : 519825/100000 ≤ 16*p-4 → b ≤ 5621/20000)
    (cost : 519825/100000 ≤ 16*p-4 → 153*10^20 ≤ A)
    (hr : (4*p-1)*a=2*u+e) (hj : (4*p-1)*b=2*u+m)
    (hs : (23013/10000-4*p)*A ≤ Q)
    (hd : -13153856250825160653662208*a + 15656107163305903263590400*b ≤ 4*S)
    (hz : 0 ≤ Z)
    (hi : 4*10^30*p+4*S+4*Q+Z ≤
      (4599107868472580437987410245376+4308704924462141539342933)*a+
      (4599146738431355060094994150192+4102531562350410729459172)*b+
      (1253*10^21)*(4*u+e+m)+ee+ef+mm+mn+em)
    (h₀ : ee ≤ 182817191578466836308*a)
    (h₁ : ef ≤ 33501454219274506623378*(a/4))
    (h₂ : mm ≤ 293232036645454278780*b)
    (h₃ : mn ≤ 322069241675223973164*(b/2))
    (h₄ : em ≤ 287055098881635452318456*(17/60*a+15/68*b)) :
    p ≤ extendedResult := by
  by_cases h : 519825/100000 ≤ 16*p-4
  · unfold diagonalResult at old
    have hx : 0 ≤ 23013/10000-4*p := by linarith only [old]
    have hsmall : 4*u+e+m ≤ 3249/5000 := by
      rw [emptyWords a b u e m _ ht hr hj]
      linarith only [old]
    have l := (mul_le_mul_of_nonneg_left (cost h) hx).trans hs
    unfold extendedResult
    linarith only [hi, ht, mix h, l, hd, hz, hsmall, h₀, h₁, h₂, h₃, h₄]
  · unfold extendedResult
    linarith only [h]

theorem extendedStrict :
    extendedResult < 574891572/10^9 ∧ extendedResult < diagonalResult := by
  norm_num [extendedResult, diagonalResult]

end
end Cloning.Variational
