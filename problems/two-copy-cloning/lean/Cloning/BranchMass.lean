import Cloning.TriangleEvents

/-! # Distribution of the squared norms in a high scoring eigenstate

We use the three-question comparison at a rational choice of parameters
and the two-question comparisons on the four links to the endpoints.
The input density matrix may be supported on a degenerate eigenspace. -/
namespace Cloning.Game.Triangle
open Matrix
noncomputable section
variable {I : Type*} [Fintype I]

private lemma eigenCross {d M : Mat I} {k : ℝ} (hd : density d)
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

theorem massScalar {s a b : ℝ} (hs : 5197/1000 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : s*a ≤ 3*a + 2*b) (hm : s*b ≤ 7/2*b + 24/11*a) :
    7*(a+b) ≤ 16*a ∧ a ≤ b := by
  constructor
  · linarith only [hm,hb,mul_le_mul_of_nonneg_right hs hb]
  · linarith only [he,ha,mul_le_mul_of_nonneg_right hs ha]

theorem mass {d E F R S P Q U V : Mat I} {k : ℝ}
    (hd : density d) (e : Data E R S P Q) (f : Data F R S U V)
    (ef : cross d E F ≤ 1/4 * avg d E + 1/4 * avg d F)
    (er : cross d E R ≤ 1/2 * avg d E + 1/2 * avg d R)
    (es : cross d E S ≤ 1/2 * avg d E + 1/2 * avg d S)
    (rf : cross d R F ≤ 1/2 * avg d R + 1/2 * avg d F)
    (sf : cross d S F ≤ 1/2 * avg d S + 1/2 * avg d F)
    (hk : 5197/1000 ≤ 4*(k-1)) (he : (E+R+S+F)*d = k • d) :
    7*(avg d E + avg d F + (avg d R + avg d S)) ≤ 16*(avg d E + avg d F) ∧
    avg d E + avg d F ≤ avg d R + avg d S := by
  have hh : (E+R+S+F)ᴴ = E+R+S+F := by
    simp only [conjTranspose_add,e.he.1,e.hr.1,e.hs.1,f.he.1]
  have u := eigenCross hd hh he (E+F)
  have v := eigenCross hd hh he (R+S)
  have a := compare hd e (a:=7/8) (b:=7/8) (c:=12/11) (l:=1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := compare hd f (a:=7/8) (b:=7/8) (c:=12/11) (l:=1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply massScalar hk (add_nonneg (diagonal_nonneg hd e.he) (diagonal_nonneg hd f.he))
    (add_nonneg (diagonal_nonneg hd e.hr) (diagonal_nonneg hd e.hs))
  · simp only [cross, Matrix.add_mul, Matrix.mul_add, e.he.2, f.he.2, avg_add] at u ef er es rf sf
    linarith only [u,ef,er,es,rf,sf]
  · simp only [cross, Matrix.add_mul, Matrix.mul_add, e.hr.2, e.hs.2, avg_add] at v a b
    linarith only [v,a,b]

theorem gameMass {n m : ℕ} {A : X → Mat (Player n)} {B : X → Mat (Player m)}
    {d : Mat (World n m)} {k : ℝ} (hd : density d)
    (ha : ∀ i, reversible (A i)) (hb : ∀ i, reversible (B i))
    (hk : 5197/1000 ≤ 4*(k-1))
    (he : (event A B (0,0)+event A B (0,1)+event A B (1,0)+event A B (1,1))*d = k • d) :
    let x := avg d (event A B (0,0)) + avg d (event A B (1,1))
    let y := avg d (event A B (0,1)) + avg d (event A B (1,0))
    7*(x+y) ≤ 16*x ∧ x ≤ y := by
  have e := (endpoint ha hb 0 1 (by decide)).exchange
  have f := endpoint ha hb 1 0 (by decide)
  apply mass hd e f _ _ _ _ _ hk he
  · exact event_pair hd ha hb _ _ true true (by decide) (by decide) (by decide) (by decide)
      _ _ (by norm_num) (by norm_num [overlapCost])
  · exact event_pair hd ha hb _ _ false true (by decide) (by decide) (by decide) (by decide)
      _ _ (by norm_num) (by norm_num [overlapCost])
  · exact event_pair hd ha hb _ _ true false (by decide) (by decide) (by decide) (by decide)
      _ _ (by norm_num) (by norm_num [overlapCost])
  · exact event_pair hd ha hb _ _ true false (by decide) (by decide) (by decide) (by decide)
      _ _ (by norm_num) (by norm_num [overlapCost])
  · exact event_pair hd ha hb _ _ false true (by decide) (by decide) (by decide) (by decide)
      _ _ (by norm_num) (by norm_num [overlapCost])

end
end Cloning.Game.Triangle

