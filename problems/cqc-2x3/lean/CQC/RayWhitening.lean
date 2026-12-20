import CQC.RayCoordinates

/-! Construct the normalized pair by Gram--Schmidt, with no inverse
matrix or spectral factorization assumptions. -/

noncomputable section
namespace CQC.Ray
open Finset

theorem Form.det_pos {G : Form} (h : 0 < G.low) : G.c^2 < G.a*G.b := by
  rw [← G.det]
  nlinarith only [h,G.low_le_first,G.low_le_second]

theorem Form.triangular {G : Form} (h : 0 < G.low) :
    ∃ p q s : ℝ, 0 < p ∧ 0 < s ∧ G = idForm.change p q 0 s := by
  have ha := lt_of_lt_of_le h G.low_le_first
  let p := Real.sqrt G.a
  let q := G.c/p
  have hp : 0 < p := Real.sqrt_pos.mpr ha
  have he : p^2 = G.a := Real.sq_sqrt ha.le
  have hq : p*q = G.c := by
    unfold q
    field_simp
  have hs : 0 < G.b-q^2 := by
    apply pos_of_mul_pos_right _ (sq_nonneg p)
    rw [mul_sub,← mul_pow, hq,he]
    exact sub_pos.mpr (det_pos h)
  refine ⟨p,q,Real.sqrt (G.b-q^2),hp,Real.sqrt_pos.mpr hs,?_⟩
  have hr := Real.sq_sqrt hs.le
  have eq : ∀ A B : Form, A.a = B.a → A.b = B.b → A.c = B.c → A = B := by
    rintro ⟨a,b,c⟩ ⟨a',b',c'⟩
    simp
    exact fun h₁ h₂ h₃ => ⟨h₁,h₂,h₃⟩
  apply eq <;> simp only [change,val,idForm] <;> linarith only [he,hq,hr]

variable {ι I δ : Type*} [Fintype ι] [Fintype I] [Fintype δ]

theorem whiten (x y : ι → ℝ) (h : 0 < (joint x y).low) :
    ∃ (u v : ι → ℝ) (p q s : ℝ), joint u v = Form.idForm ∧
      x = combine p 0 u v ∧ y = combine q s u v := by
  obtain ⟨p,q,s,hp,hs,he⟩ := Form.triangular h
  refine ⟨combine (1/p) 0 x y, combine (-q/(p*s)) (1/s) x y,p,q,s,?_,?_,?_⟩
  · rw [joint_change,he]
    simp only [Form.change,Form.val,Form.idForm]
    congr 1 <;> field_simp <;> ring
  · funext i
    simp only [combine]
    field_simp
  · funext i
    simp only [combine]
    field_simp
    ring

variable {A B : I → ι → ι → ℝ} {L β : ℝ}

theorem arbitrary_pair (ha : Resolution A) (hb : Resolution B)
    (C : Certificate δ (weighted A B β) L) (hL : 0 < L) (hβ : 0 ≤ β)
    (x y : ι → ℝ) :
    (joint x y).low * (1+β-L) ≤
      cost (fun i => subform (A i) x y) + β * cost (fun i => subform (B i) x y) := by
  by_cases h : 0 < (joint x y).low
  · obtain ⟨u,v,p,q,s,hw,hx,hy⟩ := whiten x y h
    rw [hx,hy,joint_change,hw]
    simp only [subform_change]
    exact two_cost C (realize ha hb u v hw β) hL hβ p q 0 s
  have hn : 0 ≤ (joint x y).low := by
    apply Form.low_nonneg
    intro a b
    have he := (joint x y).change_val a 0 b 0 1 0
    rw [← joint_change] at he
    simp only [mul_one,mul_zero,add_zero] at he
    rw [← he]
    simp only [Form.val,joint,one_pow,mul_one,zero_pow (by decide : 2 ≠ 0),
      mul_zero,add_zero]
    exact sum_nonneg fun _ _ => sq_nonneg _
  rw [le_antisymm (le_of_not_gt h) hn,zero_mul]
  have hc (M : I → ι → ι → ℝ) (hm : Resolution M) :
      0 ≤ cost (fun i => subform (M i) x y) := by
    apply cost_nonneg
    intro i s t
    rw [subform_val]
    exact hm.pos i _
  exact add_nonneg (hc _ ha) (mul_nonneg hβ (hc _ hb))

end CQC.Ray
