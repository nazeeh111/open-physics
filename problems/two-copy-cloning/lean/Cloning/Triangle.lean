import Cloning.Original

/-! # Joint comparison of three challenges

The neighboring endpoint is E. The two mixed events R and S lie under
single Bell tests P and Q on the player opposite that endpoint. -/

namespace Cloning.Game.Triangle
open Matrix
noncomputable section

variable {I : Type*} [Fintype I]
variable {d E R S P Q : Mat I}

/-- A pointwise consequence of positivity, written with the tested maps
on the right so that it applies to a general input density matrix. -/
lemma firstSquare (hd : density d)
    (he : projection E) (hr : projection R) (hs : projection S)
    (hp : projection P) (rp : R * P = R)
    (sps : S * P * S = (1/4 : ℝ) • S)
    (epe : E * P * E = (1/4 : ℝ) • E) (a m l : ℝ) :
    0 ≤ a^2 * avg d R + m^2 * avg d S / 4 + l^2 * avg d E / 4 -
      a*m * cross d R S - a*l * cross d R E +
      m*l * (avg d (S * P * E) + avg d (E * P * S)) := by
  have pr : P * R = R := by
    simpa only [conjTranspose_mul,hr.1,hp.1] using congrArg Matrix.conjTranspose rp
  have m := positive_avg hd (a • R - m • (S * P) - l • (E * P))
  simp only [conjTranspose_sub, conjTranspose_smul, star_trivial, conjTranspose_mul,
    he.1,hr.1,hs.1,hp.1,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    hr.2,pr,Matrix.mul_assoc] at m
  simp only [← Matrix.mul_assoc,hp.2,rp] at m
  simp only [Matrix.mul_assoc,hp.2,pr] at m
  simp only [← Matrix.mul_assoc,sps,epe,rp,avg_add,avg_sub,avg_scale] at m
  simp only [cross,avg_add]
  linarith only [m]

lemma secondSquare (hd : density d)
    (he : projection E) (hr : projection R)
    (hp : projection P) (hq : projection Q) (rp : R * P = R)
    (epe : E * P * E = (1/4 : ℝ) • E)
    (epqe : E * P * Q * E = (1/16 : ℝ) • E)
    (eqpqe : E * Q * P * Q * E = (1/16 : ℝ) • E) (b l k : ℝ) :
    0 ≤ k^2 * avg d R + l^2 * (b^2/4+1/16+b/8) * avg d E -
      k*l*b * cross d R E - k*l * (avg d (R * Q * E) + avg d (E * Q * R)) := by
  have pr : P * R = R := by
    simpa only [conjTranspose_mul,hr.1,hp.1] using congrArg Matrix.conjTranspose rp
  have eqpe : E * Q * P * E = (1/16 : ℝ) • E := by
    simpa only [conjTranspose_mul,he.1,hp.1,hq.1,conjTranspose_smul,
      star_trivial,Matrix.mul_assoc] using congrArg Matrix.conjTranspose epqe
  have m := positive_avg hd (k • R - l • (b • (E * P) + E * Q * P))
  simp only [conjTranspose_sub,conjTranspose_add,conjTranspose_smul,star_trivial,
    conjTranspose_mul,he.1,hr.1,hp.1,hq.1,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,hr.2,pr,Matrix.mul_assoc] at m
  simp only [← Matrix.mul_assoc,hp.2,rp] at m
  simp only [Matrix.mul_assoc,hp.2,pr] at m
  simp only [← Matrix.mul_assoc,eqpe,epqe,eqpqe,epe,rp,avg_add,avg_sub,avg_scale] at m
  simp only [cross,avg_add]
  linarith only [m]

structure Data (E R S P Q : Mat I) : Prop where
  he : projection E
  hr : projection R
  hs : projection S
  hp : projection P
  hq : projection Q
  rp : R * P = R
  sq : S * Q = S
  sps : S * P * S = (1/4 : ℝ) • S
  rqr : R * Q * R = (1/4 : ℝ) • R
  epe : E * P * E = (1/4 : ℝ) • E
  eqe : E * Q * E = (1/4 : ℝ) • E
  epqe : E * P * Q * E = (1/16 : ℝ) • E
  eqpqe : E * Q * P * Q * E = (1/16 : ℝ) • E
  epqpe : E * P * Q * P * E = (1/16 : ℝ) • E

theorem Data.exchange (t : Data E R S P Q) : Data E S R Q P := by
  refine ⟨t.he,t.hs,t.hr,t.hq,t.hp,t.sq,t.rp,t.rqr,t.sps,t.eqe,t.epe,?_,
    t.epqpe,t.eqpqe⟩
  simpa only [conjTranspose_mul,t.he.1,t.hp.1,t.hq.1,conjTranspose_smul,
    star_trivial,Matrix.mul_assoc] using congrArg Matrix.conjTranspose t.epqe

lemma cross_swap (d R S : Mat I) : cross d S R = cross d R S := by
  rw [cross,add_comm]
  rfl

theorem diagonal_nonneg (hd : density d) (he : projection E) : 0 ≤ avg d E := by
  simpa only [he.1,he.2] using positive_avg hd E

set_option maxHeartbeats 3200000 in
/-- A comparison of three pairings with a common endpoint. The factor l
weights the two endpoint pairings. For l = 2 the mixed pairing can be
shared between two applications. -/
theorem compareScaled (hd : density d) (t : Data E R S P Q) (x y : ℝ)
    {a b c l : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 1/4 < a*b)
    (hc : l^2*((a+b)/4+1/8) ≤ (a*b-1/4)*c) :
    x*y*cross d R S + l*(x*cross d R E + y*cross d S E) ≤
      a*x^2 * avg d R + b*y^2 * avg d S + c * avg d E := by
  have k : 0 < a*b-1/4 := sub_pos.mpr hk
  have l1 := firstSquare hd t.he t.hr t.hs t.hp t.rp t.sps t.epe (a*x) y l
  have l2 := firstSquare hd t.he t.hs t.hr t.hq t.sq t.rqr t.eqe (b*y) x l
  rw [cross_swap d R S] at l2
  have g1 := secondSquare hd t.he t.hr t.hp t.hq t.rp t.epe t.epqe t.eqpqe b l ((a*b-1/4)*x)
  have g2 := secondSquare hd t.he t.hs t.hq t.hp t.sq t.eqe t.exchange.epqe
    t.epqpe a l ((a*b-1/4)*y)
  have z := mul_le_mul_of_nonneg_right hc (diagonal_nonneg hd t.he)
  apply le_of_mul_le_mul_left _ (show 0 < 2*a*b*(a*b-1/4) by positivity)
  linarith only [mul_nonneg (mul_pos hb k).le l1, mul_nonneg (mul_pos ha k).le l2,
    mul_nonneg ha.le g1, mul_nonneg hb.le g2,
    mul_le_mul_of_nonneg_left z (mul_pos ha hb).le]

/-- A comparison of three pairings with a common endpoint. The factor l
weights the two endpoint pairings. For l = 2 the mixed pairing can be
shared between two applications. -/
theorem compare (hd : density d) (t : Data E R S P Q)
    {a b c l : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 1/4 < a*b)
    (hc : l^2*((a+b)/4+1/8) ≤ (a*b-1/4)*c) :
    cross d R S + l*(cross d R E + cross d S E) ≤
      a * avg d R + b * avg d S + c * avg d E := by
  simpa only [one_pow,one_mul,mul_one] using compareScaled hd t 1 1 ha hb hk hc

end
end Cloning.Game.Triangle
