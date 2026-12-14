import Cloning.TriangleBound

/-! # Three questions with independent nonnegative weights

For positive weights, divide all three by the candidate value. The
normalized coefficients have the form (1+a)⁻¹, (1+b)⁻¹, (1+c)⁻¹.
Here a,b correspond to 01,10 and c to 11. -/
namespace Cloning.Game.Triangle
open Matrix
open scoped Kronecker
noncomputable section

structure Parameters (a b c : ℝ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hk : 1/4 < a*b
  eq : (a*b-1/4)*c = (a+b)/4+1/8

theorem Parameters.uniform {u : ℝ} (hu : 1/2 < u) (he : 8*u^3-6*u=1) :
    Parameters u u u :=
  ⟨by linarith,by linarith,by linarith,by nlinarith,by linarith only [he]⟩

def wt (x : ℝ) := (1+x)⁻¹

lemma normalize {a : ℝ} (h : 0 < a) : wt a ^ 2 + a * wt a ^ 2 = wt a := by
  rw [← one_add_mul,sq,← mul_assoc]
  rw [wt,mul_inv_cancel₀ (by linarith),one_mul]

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {a b c : ℝ}

theorem weighted {d E R S P Q : Mat I}
    (hd : density d) (t : Data E R S P Q) (u : Parameters a b c) :
    wt a * avg d R + wt b * avg d S + wt c * avg d E ≤ 1 := by
  let l := wt c
  let x := wt a
  let y := wt b
  have c0 : l^2*((a+b)/4+1/8) ≤ (a*b-1/4)*(l^2*c) := by
    rw [← u.eq]
    exact le_of_eq (by ring)
  have cmp := compareScaled hd t x y u.ha u.hb u.hk c0
  let M := x • R + y • S + l • E
  have h : Mᴴ = M := by
    simp only [M,conjTranspose_add,conjTranspose_smul,star_trivial,t.hr.1,t.hs.1,t.he.1]
  have z : avg d M ≤ (1:ℝ) := by
    by_contra! bad
    have p := variance hd h
    have q := mul_pos (lt_trans zero_lt_one bad) (sub_pos.mpr bad)
    have f : avg d (M*M) ≤ avg d M := by
      have xa : x^2 + a*x^2 = x := normalize u.ha
      have yb : y^2 + b*y^2 = y := normalize u.hb
      have lc : l^2 + c*l^2 = l := normalize u.hc
      simp only [cross,avg_add] at cmp
      simp only [M,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
        t.he.2,t.hr.2,t.hs.2,avg_scale,avg_add]
      linarith only [cmp,congrArg (· * avg d R) xa,congrArg (· * avg d S) yb,
        congrArg (· * avg d E) lc]
    linarith only [p,q,f]
  simpa only [M,avg_add,avg_scale] using z

def threePay (a b c : ℝ) (v : X → ℝ) :=
  wt a * v (0,1) + wt b * v (1,0) + wt c * v (1,1)

def reversibleVectorScores : Set (X → ℝ) :=
  {p | ∃ (n m : ℕ), 0 < n ∧ 0 < m ∧ ∃ (d : Mat (World n m))
      (A : X → Mat (Player n)) (B : X → Mat (Player m)),
    density d ∧ (∀ x, reversible (A x)) ∧ (∀ x, reversible (B x)) ∧
    p = fun x => avg d (event A B x)}

/-- The attainable vectors of four conditional scores in the channel model. -/
def channelVectorScores : Set (X → ℝ) :=
  {p | ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty I) (_ : Nonempty J)
      (d : Mat (X × I × J)) (A : X → Mat (I × X)) (B : X → Mat (J × X)),
      density d ∧ (∀ x, cptp (A x)) ∧ (∀ x, cptp (B x)) ∧
      p = fun x => (Matrix.trace (testBoth x * received d (A x) (B x))).re}

private lemma rectangularAdj {L M N O : Type*} (U : Matrix L M ℂ) (V : Matrix N O ℂ) :
    (U ⊗ₖ V)ᴴ = Uᴴ ⊗ₖ Vᴴ := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [mul_comm]

lemma vectorScores : channelVectorScores = reversibleVectorScores := by
  classical
  ext p
  constructor
  · rintro ⟨J,K,fj,fk,nj,nk,d,A,B,hd,ha,hb,rfl⟩
    choose W hw ha' using fun x => stackChannel _ (ha x)
    choose T ht hb' using fun x => stackChannel _ (hb x)
    let o : X := (0,0)
    choose U hu hw' using fun x => extendColumns _ _ (hw o) (hw x)
    choose V hv ht' using fun x => extendColumns _ _ (ht o) (ht x)
    let L := applyLocal (W o) (T o)
    have hL : Lᴴ * L = 1 := by
      unfold L applyLocal
      rw [rectangularAdj,rectangularAdj,← mul_kronecker_mul,← mul_kronecker_mul,
        conjTranspose_one,Matrix.one_mul,hw,ht,one_kronecker_one,one_kronecker_one]
    refine ⟨_,_,Fintype.card_pos,Fintype.card_pos,L*d*Lᴴ,U,V,
      embeddedDensity _ hL hd,hu,hv,?_⟩
    funext x
    have h : both (U x) (V x) * L = applyLocal (W x) (T x) := by
      unfold L
      rw [stackProduct,hw',ht']
    rw [← ha',← hb',receiveStack,testDiscard,← event_value,← h,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  · rintro ⟨n,m,hn,hm,d,A,B,hd,ha,hb,rfl⟩
    refine ⟨Player n,Player m,inferInstance,inferInstance,⟨0,0,⟨0,hn⟩⟩,⟨0,0,⟨0,hm⟩⟩,
      d,fun x => matrixUnits (A x),fun x => matrixUnits (B x),hd,
      fun x => isometryChannel _ (ha x).2,fun x => isometryChannel _ (hb x).2,?_⟩
    funext x
    rw [receiveStack,testDiscard,stackBoth,← event_value]
    simp only [Matrix.mul_assoc]

theorem threeUpper (u : Parameters a b c) {v : X → ℝ} (h : v ∈ channelVectorScores) :
    threePay a b c v ≤ 1 := by
  rw [vectorScores] at h
  obtain ⟨n,m,_,_,d,A,B,hd,ha,hb,rfl⟩ := h
  exact weighted hd (endpoint ha hb 1 0 (by decide)) u

end
end Cloning.Game.Triangle
