import Q733.Rename
import Mathlib.Tactic.Abel

/-! Pauli transvections preserve scalar detection up to reindexing.
The local cases suffice to turn X into an arbitrary single-site axis. -/
namespace Q733.Binary
noncomputable section
open Matrix Finset
open scoped Matrix
set_option maxHeartbeats 700000

def unitPhase (p : Label) : ℂ :=
  if char p.2 p.1 = 1 then Complex.I else 1

def skew (p : Label) : Op := unitPhase p • W p

lemma sign_pm (x : Bit) : sign x = 1 ∨ sign x = -1 := by
  unfold sign
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma char_pm (x y : Ket) : char x y = 1 ∨ char x y = -1 := sign_pm _

lemma comm_pm (p q : Label) : comm p q = 1 ∨ comm p q = -1 := by
  unfold comm char
  rw [← sign_sum]
  exact sign_pm _

lemma skew_star (p : Label) : (skew p)ᴴ = -skew p := by
  rw [skew,conjTranspose_smul,adj,trans,smul_smul,← neg_smul]
  have h : star (unitPhase p) * char p.2 p.1 = -unitPhase p := by
    rcases char_pm p.2 p.1 with a|a
    · simp [unitPhase,a,Complex.star_def]
    · norm_num [unitPhase,a]
  rw [h]

lemma skew_square (p : Label) : skew p * skew p = -(1:Op) := by
  have zero : p+p = 0 := Prod.ext (twice _) (twice _)
  rw [skew,Matrix.smul_mul,Matrix.mul_smul,product,zero,W_zero,smul_smul,smul_smul]
  rcases char_pm p.2 p.1 with a|a
  · simp [unitPhase,a,Complex.I_mul_I]
  · norm_num [unitPhase,a]

lemma skew_comm (p q : Label) :
    skew p * W q = comm p q • (W q * skew p) := by
  have h : W p * W q = comm p q • (W q * W p) := by
    rw [product, product q p, smul_smul, comm, mul_assoc, char_sq, mul_one, add_comm]
  rw [skew,Matrix.smul_mul,Matrix.mul_smul,h,smul_comm]

def rotate (p : Label) : Op := ((1+Complex.I)/2 : ℂ) • (1 + skew p)

lemma rotate_apply (p q : Label) :
    (rotate p)ᴴ * W q * rotate p =
      if comm p q = 1 then W q else W q * skew p := by
  let z : ℂ := (1+Complex.I)/2
  have hz : star z * z * 2 = 1 := by
    have h : star z = (1-Complex.I)/2 := by
      simp [z,Complex.star_def,sub_eq_add_neg]
    rw [h]
    calc
      _ = (1-Complex.I*Complex.I)/2 := by unfold z; ring
      _ = 1 := by rw [Complex.I_mul_I]; norm_num
  have half (A : Op) : star z • z • (A+A) = A := by
    rw [smul_smul, ← two_smul ℂ, smul_smul, hz, one_smul]
  change (z • (1 + skew p))ᴴ * W q * (z • (1 + skew p)) = _
  rw [conjTranspose_smul,conjTranspose_add,conjTranspose_one,skew_star,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,← sub_eq_add_neg,
    Matrix.sub_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,Matrix.sub_mul]
  have h2 : skew p * W q * skew p = comm p q • (-W q) := by
    rw [skew_comm,Matrix.smul_mul,Matrix.mul_assoc,skew_square,Matrix.mul_neg,Matrix.mul_one]
  rw [h2,skew_comm]
  rcases comm_pm p q with h|h
  · rw [if_pos h,h,one_smul,one_smul]
    have e (A B : Op) : A-B+(B- -A) = A+A := by abel
    rw [e,half]
  · have hn : comm p q ≠ 1 := by rw [h]; norm_num
    rw [if_neg hn,h,neg_smul,neg_smul,one_smul,one_smul,neg_neg]
    have e (A B : Op) : A- -B+(B-A) = B+B := by abel
    rw [e,half]

lemma rotate_unitary (p : Label) : (rotate p)ᴴ * rotate p = 1 := by
  have h : comm p 0 = 1 := by simp [comm]
  simpa only [if_pos h,W_zero,Matrix.mul_one] using rotate_apply p 0

def reindex (p q : Label) := if comm p q = 1 then q else p+q

lemma reindex_invol (p q : Label) : reindex p (reindex p q) = q := by
  have h : comm p (p+q) = comm p q := by
    simp only [comm,Prod.fst_add,Prod.snd_add,char_add,char_add']
    calc
      _ = char p.2 p.1 * char p.2 p.1 * (char p.2 q.1 * char q.2 p.1) := by ring
      _ = _ := by rw [char_sq,one_mul]
  have eq : p+p=0 := Prod.ext (twice _) (twice _)
  by_cases hq : comm p q = 1
  · simp only [reindex,hq,if_true]
  · simp only [reindex,h,hq,if_false,← add_assoc,eq,zero_add]

lemma rotate_detects {k : ℕ} {V : Frame k} {p q : Label}
    (h : detected V (reindex p q)) : detected (rotate p * V) q := by
  have u : cut (rotate p * V) (W q) =
      cut V ((rotate p)ᴴ * W q * rotate p) := by
    simp only [cut,conjTranspose_mul,Matrix.mul_assoc]
  obtain ⟨c,hc⟩ := h
  rw [reindex] at hc
  rw [rotate_apply] at u
  by_cases a : comm p q = 1
  · rw [if_pos a] at hc u
    exact ⟨c,u.trans hc⟩
  · rw [if_neg a] at hc u
    rw [skew,Matrix.mul_smul,product,add_comm q p] at u
    refine ⟨unitPhase p * char q.2 p.1 * c,?_⟩
    rw [u,cut, Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul]
    unfold cut at hc
    rw [hc,smul_smul, smul_smul]

def crossSign (a : Fin 3) (x y : Bit) :=
  (axes a).2*x+(axes a).1*y

lemma comm_site (a : Fin 3) (i : Site) (q : Label) :
    comm (atSite i a) q = sign (crossSign a (q.1 i) (q.2 i)) := by
  unfold comm atSite
  rw [char_swap q.2,char_single,char_single,← sign_sum]
  rfl

lemma sign_eq (x : Bit) : sign x = 1 ↔ x=0 := by
  unfold sign
  split
  · simp_all
  · norm_num
    assumption

lemma reindex_wt (a : Fin 3) (i : Site) (q : Label) :
    wt (reindex (atSite i a) q) = wt q := by
  simp only [reindex,comm_site,sign_eq]
  split
  · rfl
  next h =>
    have hc : ∀ t x y, crossSign t x y ≠ 0 →
        ¬(x=0 ∧ y=0) ∧ ¬((axes t).1+x=0 ∧ (axes t).2+y=0) := by decide +kernel
    have hx := hc a _ _ h
    unfold wt
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases he : j=i
    · subst j
      simp only [cell,Prod.fst_add,Prod.snd_add,Pi.add_apply,atSite,
        Pi.single_eq_same,if_neg hx.1,if_neg hx.2]
    · simp [cell,atSite,Pi.single_apply,he]

def axisTurn (a : Fin 3) : Fin 3 := if a=1 then 2 else if a=2 then 1 else 0

lemma turn_axis (a : Fin 3) (i : Site) :
    reindex (atSite i (axisTurn a)) (atSite i a) = atSite i 0 := by
  simp only [reindex,comm_site,sign_eq]
  have hc : ∀ t, (if crossSign (axisTurn t) (axes t).1 (axes t).2=0 then
      axes t else axes (axisTurn t)+axes t) = axes 0 := by decide +kernel
  let v := fun u : Bit × Bit => ((Pi.single i u.1,Pi.single i u.2) : Label)
  have he (u w : Bit × Bit) : v (u+w) = v u + v w := by
    apply Prod.ext <;> funext j <;> simp [v,Pi.single_apply] <;> split <;> simp
  have ht := congrArg v (hc a)
  rw [apply_ite v, he] at ht
  simp only [atSite,Pi.single_eq_same]
  exact ht

lemma turn_pair (a c : Fin 3) (i j : Site) (h : i≠j) :
    reindex (atSite i (axisTurn a)) (atSite i a + atSite j c)
    = atSite i 0 + atSite j c := by
  have q : comm (atSite i (axisTurn a)) (atSite i a + atSite j c) =
      comm (atSite i (axisTurn a)) (atSite i a) := by
    rw [comm_site,comm_site]
    simp [atSite,Pi.single_apply,h]
  have m := turn_axis a i
  rw [reindex] at m
  rw [reindex,q,← add_assoc]
  split at m
  next h1 => rw [if_pos h1,m]
  next h1 => rw [if_neg h1,m]

theorem turn_attain {new : Label} {a : Fin 3} {i : Site}
    (h : Attain (reindex (atSite i a) new)) : Attain new := by
  obtain ⟨V,hV,hw⟩ := h
  let U := rotate (atSite i a)
  refine ⟨U * V,?_,?_⟩
  · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ U,rotate_unitary,
      Matrix.one_mul,hV]
  intro p hl hu he
  apply rotate_detects (p:=atSite i a)
  apply hw
  · rw [reindex_wt];exact hl
  · rw [reindex_wt];exact hu
  · intro e
    exact he (by simpa only [reindex_invol] using congrArg (reindex (atSite i a)) e)

end
end Q733.Binary
