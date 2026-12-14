import Cloning.Weighted

/-! # The five matchings used by the three-question strategy

All five vectors are unnormalized. The referee bits and Bob's last
bit determine all other entries on each support. -/
namespace Cloning.Game.Triangle
open Matrix
open Cloning.Circuit (Index Local)
noncomputable section

inductive Link where
  | root | left | leftCross | right | rightCross
  deriving DecidableEq, Fintype
open Link

def pattern : Link → X → Q → Local
  | root, r, f => (f,r.1,r.2)
  | left, r, f => (r.1,f,r.2)
  | leftCross, r, f => (r.1,r.2,f)
  | right, r, f => (r.2,r.1,f)
  | rightCross, r, f => (r.2,f,r.1)

def mark (t : Link) (i : Index) : ℝ :=
  if i.2.1.2.1 = 0 ∧ i.2.1.2.2 = 0 ∧
     (i.2.1.1,i.2.2.1,i.2.2.2.1) = pattern t i.1 i.2.2.2.2 then 1 else 0

def wave (x : Index → ℝ) : Index → ℂ := fun i => x i

def dot (x y : Index → ℝ) := ∑ i, x i * y i

lemma dot_comm (x y : Index → ℝ) : dot x y = dot y x := by simp [dot,mul_comm]
lemma dot_l (x y z : Index → ℝ) : dot (x+y) z = dot x z + dot y z := by
  simp [dot,add_mul,Finset.sum_add_distrib]
lemma dot_r (x y z : Index → ℝ) : dot x (y+z) = dot x y + dot x z := by
  simp [dot,mul_add,Finset.sum_add_distrib]
lemma dot_sl (t : ℝ) (x y : Index → ℝ) : dot (t • x) y = t * dot x y := by
  simp [dot,Finset.mul_sum,mul_assoc]
lemma dot_sr (t : ℝ) (x y : Index → ℝ) : dot x (t • y) = t * dot x y := by
  rw [dot_comm,dot_sl,dot_comm y]

def hits (t u : Link) : ℕ :=
  let h := fun (i j k : Q) => if pattern t (i,j) k = pattern u (i,j) k then 1 else 0
  ((h 0 0 0+h 0 0 1)+(h 0 1 0+h 0 1 1))+((h 1 0 0+h 1 0 1)+(h 1 1 0+h 1 1 1))

def odd : Link → Bool
  | left | right => true
  | _ => false

theorem matchings : ∀ t u : Link,
    hits t u = if t=u then 8 else if odd t = odd u then 2 else 4 := by
  decide +kernel

def ordered : (X × Q × Local × Q × Q) ≃ Index where
  toFun i := (i.1,(i.2.2.1.1,i.2.2.2.1,i.2.2.2.2),i.2.2.1.2.1,i.2.2.1.2.2,i.2.1)
  invFun i := (i.1,i.2.2.2.2,(i.2.1.1,i.2.2.1,i.2.2.2.1),i.2.1.2.1,i.2.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma cell_hit (t u : Link) (r : X) (f : Q) :
    (∑ v, mark t (ordered (r,f,v)) * mark u (ordered (r,f,v))) =
      if pattern t r f = pattern u r f then 1 else 0 := by
  rw [Finset.sum_eq_single_of_mem (pattern t r f, (0:Q), (0:Q)) (Finset.mem_univ _)]
  · simp only [ordered,Equiv.coe_fn_mk,mark,Prod.mk.eta,true_and,if_true,one_mul]
  · rintro ⟨⟨a,b,c⟩,x,y⟩ _ h
    by_cases z : x=0 ∧ y=0 ∧ (a,b,c) = pattern t r f
    · rcases z with ⟨rfl,rfl,z⟩
      exact (h (by rw [z])).elim
    simp [ordered,mark,z]

lemma mark_dot (t u : Link) : dot (mark t) (mark u) = (hits t u : ℝ) := by
  unfold dot
  rw [← Equiv.sum_comp ordered,Fintype.sum_prod_type]
  have core (r : X) : (∑ z, mark t (ordered (r,z)) * mark u (ordered (r,z))) =
      ∑ f, if pattern t r f = pattern u r f then 1 else (0:ℝ) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun f _ => cell_hit t u r f)
  simp_rw [core]
  simp only [Circuit.four,Fin.sum_univ_two,hits,Nat.cast_add,Nat.cast_ite,Nat.cast_one,
    Nat.cast_zero,add_assoc]

def Rvec (b : ℝ) := (2*b) • mark left + mark leftCross
def Svec (a : ℝ) := (2*a) • mark right + mark rightCross
def Evec (a b : ℝ) := (4*(a*b-1/4)) • mark root
def state3 (a b : ℝ) := Rvec b + Svec a + Evec a b

theorem norm_eq {a b c : ℝ} (h : Parameters a b c) :
    dot (state3 a b) (state3 a b) = (1+a)*dot (Rvec b) (Rvec b) +
      (1+b)*dot (Svec a) (Svec a) + (1+c)*dot (Evec a b) (Evec a b) := by
  simp only [state3,Rvec,Svec,Evec,dot_l,dot_r,dot_sl,dot_sr,mark_dot,matchings]
  simp (config := {decide := true}) only [ite_true,ite_false,odd,Nat.cast_ofNat]
  linarith only [congrArg (· * (a*b-1/4)) h.eq]

theorem norm_pos {a b c : ℝ} (h : Parameters a b c) :
    0 < dot (state3 a b) (state3 a b) := by
  have z (f : Index → ℝ) : 0 ≤ dot f f :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (f i)
  have p : 0 < dot (Evec a b) (Evec a b) := by
    rw [Evec,dot_sl,dot_sr,mark_dot,matchings]
    have : 0 < a*b-1/4 := sub_pos.mpr h.hk
    norm_num
    positivity
  rw [norm_eq h]
  exact add_pos_of_nonneg_of_pos
    (add_nonneg (mul_nonneg (by linarith [h.ha]) (z _)) (mul_nonneg (by linarith [h.hb]) (z _)))
    (mul_pos (by linarith [h.hc]) p)

end
end Cloning.Game.Triangle
