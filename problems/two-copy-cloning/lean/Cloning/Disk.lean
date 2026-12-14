import Cloning.TriangleEvents
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The necessary complex disk condition on three accepted vectors -/
namespace Cloning.Game.Triangle
open Matrix
open scoped InnerProductSpace ComplexConjugate
noncomputable section

section Abstract
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "ip" => inner (𝕜 := ℂ)

private lemma remove (x y : H) (hx : ip x x = 1) (hy : ip y y = 1) :
    ‖x - ip y x • y‖ = Real.sqrt (1 - ‖ip x y‖^2) := by
  have u : ip (x - ip y x • y) y = 0 := by
    rw [inner_sub_left,inner_smul_left,inner_conj_symm,hy,mul_one,sub_self]
  have r : ip (x - ip y x • y) (x - ip y x • y) = 1 - (‖ip x y‖ : ℂ)^2 := by
    rw [inner_sub_right,inner_smul_right,u,mul_zero,sub_zero,
        inner_sub_left,inner_smul_left,inner_conj_symm,hx,
        ← inner_conj_symm y x, Complex.mul_conj,Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),r]
  have a : ((‖ip x y‖ : ℂ)^2) = ((‖ip x y‖^2 : ℝ) : ℂ) := by simp
  rw [a]
  simp
  rw [a,Complex.ofReal_re]

theorem chord (x y z : H) (hx : ip x x = 1) (hy : ip y y = 1) (hz : ip z z = 1) :
    ‖ip x z - ip x y * ip y z‖ ≤
      Real.sqrt (1 - ‖ip x y‖^2) * Real.sqrt (1 - ‖ip y z‖^2) := by
  have u : ip (x - ip y x • y) y = 0 := by
    rw [inner_sub_left,inner_smul_left,inner_conj_symm,hy,mul_one,sub_self]
  have h := norm_inner_le_norm (𝕜 := ℂ) (x - ip y x • y) (z - ip y z • y)
  rw [remove x y hx hy,remove z y hz hy,inner_sub_right,inner_smul_right,
      u,mul_zero,sub_zero,inner_sub_left,inner_smul_left,inner_conj_symm] at h
  rwa [norm_inner_symm (𝕜 := ℂ) z y] at h

end Abstract

variable {I : Type*} [Fintype I]
def pairing (x y : I → ℂ) : ℂ := star x ⬝ᵥ y

private lemma disk (x y z : I → ℂ) (hx : pairing x x = 1)
    (hy : pairing y y = 1) (hz : pairing z z = 1) :
    ‖pairing x z - pairing x y * pairing y z‖ ≤
      Real.sqrt (1 - ‖pairing x y‖^2) * Real.sqrt (1 - ‖pairing y z‖^2) := by
  let f := (WithLp.equiv 2 (I → ℂ)).symm
  have h (u v : I → ℂ) : inner (𝕜 := ℂ) (f u) (f v) = pairing u v := by
    rw [pairing,dotProduct_comm]
    exact EuclideanSpace.inner_piLp_equiv_symm _ _
  simpa only [h] using chord (f x) (f y) (f z) (by rw [h,hx]) (by rw [h,hy]) (by rw [h,hz])

variable {E L S R P Q : Mat I} {x y z : I → ℂ}

private lemma move (hp : projection P) (x y : I → ℂ) :
    pairing (P *ᵥ x) y = pairing x (P *ᵥ y) := by
  rw [pairing,pairing,star_mulVec,hp.1,dotProduct_mulVec]

private lemma fixed (hp : projection P) (hx : P *ᵥ x = x) (y : I → ℂ) :
    pairing x (P *ᵥ y) = pairing x y := by rw [← move hp,hx]

private lemma restrict_pair (he : projection E) (hz : E *ᵥ z = z)
    (nz : pairing z z = 1) {r : ℝ} (h : E*L*E = r • E) :
    pairing z (L *ᵥ z) = (r : ℂ) := by
  calc
    _ = pairing z ((E*L*E) *ᵥ z) := by rw [← mulVec_mulVec,← mulVec_mulVec,hz,fixed he hz]
    _ = _ := by rw [h,smul_mulVec_assoc,hz,pairing,dotProduct_smul,← pairing,nz,Complex.real_smul,mul_one]

private lemma ps (s : ℝ) (u v : I → ℂ) :
    pairing (s • u) v = (s : ℂ)*pairing u v := by
  rw [pairing,pairing,star_smul,star_trivial,smul_dotProduct,Complex.real_smul]

private lemma sp (s : ℝ) (u v : I → ℂ) :
    pairing u (s • v) = (s : ℂ)*pairing u v := by
  rw [pairing,pairing,dotProduct_smul,Complex.real_smul]

private lemma half (he : projection E) (hp : projection P)
    (hz : E *ᵥ z = z) (nz : pairing z z = 1)
    (h : E * P * E = (1/4 : ℝ) • E) :
    pairing ((2:ℝ) • (P *ᵥ z)) ((2:ℝ) • (P *ᵥ z)) = 1 := by
  rw [ps,sp,move hp,mulVec_mulVec,hp.2,restrict_pair he hz nz h]
  norm_num

def Region (a b c : ℂ) : Prop :=
  ‖a*(1/2)-c*b‖ ≤ Real.sqrt (1-‖a‖^2) * Real.sqrt (3/4) +
                    Real.sqrt (1-‖c‖^2) * Real.sqrt (1-‖b‖^2)

/-- Opposite endpoint overlaps of the same magnitude as the scalar
optimizer at maximal mixed overlap cannot occur. -/
theorem signedExclusion {a : ℂ} (ha : ‖a‖^2 = 3/4) : ¬Region a (-a) 1 := by
  intro h
  unfold Region at h
  rw [show a*(1/2)-1*(-a) = a*((3:ℂ)/2) by ring,norm_mul,norm_one,ha] at h
  have g : ‖(3:ℂ)/2‖ = 3/2 := by norm_num
  rw [g] at h
  have l : Real.sqrt (3/4) ≤ 1 := by rw [Real.sqrt_le_iff]; norm_num
  have f : Real.sqrt (1-3/4) ≤ 1/2 := by rw [Real.sqrt_le_iff]; norm_num
  have u : 1/2 < ‖a‖ := by nlinarith [norm_nonneg a]
  have c := mul_le_mul f l (Real.sqrt_nonneg _) (by norm_num)
  rw [one_pow,sub_self,Real.sqrt_zero,zero_mul,add_zero] at h
  linarith

/-- The two endpoint directions may differ. The last coordinate
is half their complex inner product. -/
def TwoRegion (a b c d : ℂ) : Prop :=
  ‖a*d-c*b‖ ≤ Real.sqrt (1-‖a‖^2) * Real.sqrt (1-‖d‖^2) +
              Real.sqrt (1-‖c‖^2) * Real.sqrt (1-‖b‖^2)

theorem twoRegion {p : I → ℂ} (t : Data E R S P Q)
    (hx : R *ᵥ x = x) (hy : S *ᵥ y = y) (hz : E *ᵥ z = z)
    (hp : E *ᵥ p = p) (np : pairing p p = 1)
    (nx : pairing x x = 1) (ny : pairing y y = 1) (nz : pairing z z = 1) :
    TwoRegion (2 * pairing x p) (2 * pairing y z) (2 * pairing x y) (pairing p z/2) := by
  have px : P *ᵥ x = x := by
    have k : P*R = R := by
      simpa only [conjTranspose_mul,t.hr.1,t.hp.1] using congrArg Matrix.conjTranspose t.rp
    calc
      _ = P *ᵥ (R *ᵥ x) := by rw [hx]
      _ = _ := by rw [mulVec_mulVec,k,hx]
  have qy : Q *ᵥ y = y := by
    have k : Q*S = S := by
      simpa only [conjTranspose_mul,t.hs.1,t.hq.1] using congrArg Matrix.conjTranspose t.sq
    calc
      _ = Q *ᵥ (S *ᵥ y) := by rw [hy]
      _ = _ := by rw [mulVec_mulVec,k,hy]
  let u := (2:ℝ) • (P *ᵥ p)
  let v := (4:ℝ) • (P *ᵥ (Q *ᵥ z))
  let w := (2:ℝ) • (Q *ᵥ x)
  let r := (2:ℝ) • (Q *ᵥ z)
  have nu : pairing u u = 1 := half t.he t.hp hp np t.epe
  have nw : pairing w w = 1 := half t.hr t.hq hx nx t.rqr
  have nr : pairing r r = 1 := half t.he t.hq hz nz t.eqe
  have qp : pairing z ((Q*P*Q) *ᵥ z) = ((1/16:ℝ) : ℂ) :=
    restrict_pair t.he hz nz (by simpa only [Matrix.mul_assoc] using t.eqpqe)
  have pq : pairing p ((P*Q) *ᵥ z) = ((1/16:ℝ) : ℂ) * pairing p z := by
    have kk : E*(P*Q)*E = (1/16:ℝ) • E := by simpa only [Matrix.mul_assoc] using t.epqe
    calc
      _ = pairing p ((E*(P*Q)*E) *ᵥ z) := by
        conv_rhs => rw [← mulVec_mulVec,hz,← mulVec_mulVec,fixed t.he hp]
      _ = _ := by rw [kk,smul_mulVec_assoc,hz,pairing,dotProduct_smul,← pairing,Complex.real_smul]
  have nv : pairing v v = 1 := by
    unfold v
    rw [ps,sp,move t.hp,mulVec_mulVec _ P,t.hp.2,move t.hq,mulVec_mulVec,mulVec_mulVec,qp]
    norm_num
  have uv : pairing u v = pairing p z/2 := by
    unfold u v
    rw [ps,sp,move t.hp,mulVec_mulVec _ P,t.hp.2,mulVec_mulVec,pq]
    push_cast
    ring
  have xu : pairing x u = 2 * pairing x p := by
    unfold u
    rw [sp,fixed t.hp px]
    norm_num
  have wy : pairing w y = 2 * pairing x y := by
    unfold w
    rw [ps,move t.hq,qy]
    norm_num
  have yr : pairing y r = 2 * pairing y z := by
    unfold r
    rw [sp,fixed t.hq qy]
    norm_num
  have eq : pairing x v = pairing w r := by
    unfold v w r
    rw [sp,fixed t.hp px,ps,sp,move t.hq,mulVec_mulVec,t.hq.2]
    push_cast
    ring
  have g := disk x u v nx nu nv
  have k := disk w y r nw ny nr
  rw [xu,uv,eq] at g
  rw [wy,yr] at k
  unfold TwoRegion
  let a := 2 * pairing x p * (pairing p z/2)
  let b := 2 * pairing x y * (2 * pairing y z)
  have dd := dist_triangle a (pairing w r) b
  rw [dist_comm a (pairing w r), dist_eq_norm,dist_eq_norm,dist_eq_norm] at dd
  exact dd.trans (add_le_add g k)

theorem region (t : Data E R S P Q)
    (hx : R *ᵥ x = x) (hy : S *ᵥ y = y) (hz : E *ᵥ z = z)
    (nx : pairing x x = 1) (ny : pairing y y = 1) (nz : pairing z z = 1) :
    Region (2 * pairing x z) (2 * pairing y z) (2 * pairing x y) := by
  have h := twoRegion t hx hy hz hz nz nx ny nz
  unfold TwoRegion at h
  have hq : 1 - ‖(1/2:ℂ)‖^2 = (3:ℝ)/4 := by norm_num
  rw [nz,hq] at h
  exact h

theorem gameRegion {n m : ℕ} {A : X → Mat (Player n)} {B : X → Mat (Player m)}
    (ha : ∀ i, reversible (A i)) (hb : ∀ i, reversible (B i))
    {x y z : World n m → ℂ}
    (hx : event A B (0,1) *ᵥ x = x) (hy : event A B (1,0) *ᵥ y = y)
    (hz : event A B (1,1) *ᵥ z = z)
    (nx : pairing x x = 1) (ny : pairing y y = 1) (nz : pairing z z = 1) :
    Region (2 * pairing x z) (2 * pairing y z) (2 * pairing x y) :=
  region (endpoint ha hb 1 0 (by decide)) hx hy hz nx ny nz

theorem gameTwoRegion {n m : ℕ} {A : X → Mat (Player n)} {B : X → Mat (Player m)}
    (ha : ∀ i, reversible (A i)) (hb : ∀ i, reversible (B i))
    {x y z p : World n m → ℂ}
    (hx : event A B (0,1) *ᵥ x = x) (hy : event A B (1,0) *ᵥ y = y)
    (hz : event A B (1,1) *ᵥ z = z)
    (hp : event A B (1,1) *ᵥ p = p) (np : pairing p p = 1)
    (nx : pairing x x = 1) (ny : pairing y y = 1) (nz : pairing z z = 1) :
    TwoRegion (2 * pairing x p) (2 * pairing y z) (2 * pairing x y) (pairing p z/2) :=
  twoRegion (endpoint ha hb 1 0 (by decide)) hx hy hz hp np nx ny nz

theorem commonExclusion {n m : ℕ} {A : X → Mat (Player n)} {B : X → Mat (Player m)}
    (ha : ∀ i, reversible (A i)) (hb : ∀ i, reversible (B i))
    {x y z p : World n m → ℂ}
    (hx : event A B (0,1) *ᵥ x = x) (hy : event A B (1,0) *ᵥ y = y)
    (hz : event A B (1,1) *ᵥ z = z)
    (hp : event A B (1,1) *ᵥ p = p) (np : pairing p p = 1)
    (nx : pairing x x = 1) (ny : pairing y y = 1) (nz : pairing z z = 1)
    (hxp : pairing x p = 1/2) (hyz : pairing y z = 1/2)
    (hpz : pairing p z = 0) : pairing x y = 0 := by
  have h := gameTwoRegion ha hb hx hy hz hp np nx ny nz
  unfold TwoRegion at h
  rw [hxp,hyz,hpz] at h
  norm_num at h
  apply norm_eq_zero.mp
  linarith [norm_nonneg (pairing x y)]


end
end Cloning.Game.Triangle
