import CQC.HiddenInterpret

/-! Spatial coverage of successful subdivision. Endpoints may
belong to either child. -/

noncomputable section
namespace CQC.Hidden.Cert

def node (i n : Nat) := val (fr i n)

theorem left_child (i n : Nat) : node (2*i) (2*n+1) = node i n := by
  simp only [node,fr_val]
  push_cast
  have h : (2:ℝ)*n+1+1 = 2*(n+1) := by ring
  rw [h]
  field_simp
  ring

theorem right_child (i n : Nat) : node (2*i+1+1) (2*n+1) = node (i+1) n := by
  rw [show 2*i+1+1 = 2*(i+1) by omega,left_child]

theorem middle_child (i n : Nat) : node (2*i+1) (2*n+1) =
    (node i n + node (i+1) n)/2 := by
  simp only [node,fr_val]
  push_cast
  have h : (2:ℝ)*n+1+1 = 2*(n+1) := by ring
  rw [h]
  field_simp
  ring

def hit (i n : Nat) (x : ℝ) : Prop :=
  0 ≤ node i n ∧ node i n ≤ x ∧ x ≤ node (i+1) n ∧ node (i+1) n ≤ 1

theorem split_hit {i n : Nat} {x : ℝ} (h : hit i n x) :
    hit (2*i) (2*n+1) x ∨ hit (2*i+1) (2*n+1) x := by
  rcases h with ⟨h₁,h₂,h₃,h₄⟩
  unfold hit
  rw [left_child,right_child,middle_child]
  rcases le_total x ((node i n + node (i+1) n)/2) with ht|ht
  · exact Or.inl ⟨h₁,h₂,ht,by linarith⟩
  · exact Or.inr ⟨by linarith,ht,h₃,h₄⟩

theorem at_box {i j n : Nat} {p b : ℝ} (hp : hit i n p) (hb : hit j n b)
    (hp' : p < 1) (hb' : 0 < b) (hb'' : b < 1) : InBox (box i j n) p b :=
  ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,hp',hb.1,hb.2.1,hb.2.2.1,hb.2.2.2,hb',hb''⟩

theorem check_yields {p b : ℝ} (hp' : p < 1) (hb' : 0 < b) (hb'' : b < 1)
    {k i j n : Nat} (hc : check k i j n = true) (hp : hit i n p) (hb : hit j n b) :
    ∃ W : Rect, InBox W p b ∧ W.good := by
  induction k generalizing i j n with
  | zero =>
    exact ⟨_,at_box hp hb hp' hb' hb'',(ok_val i j n).mp hc⟩
  | succ k ih =>
    rw [check,Bool.or_eq_true] at hc
    rcases hc with h|h
    · exact ⟨_,at_box hp hb hp' hb' hb'',(ok_val i j n).mp h⟩
    simp only [Bool.and_eq_true] at h
    rcases split_hit hp with h₁|h₁ <;> rcases split_hit hb with h₂|h₂ <;>
      exact ih (by tauto) h₁ h₂

theorem hit_unit {x : ℝ} (hx : 0 ≤ x) (ht : x < 1) : hit 0 0 x := by
  norm_num [hit,node,fr_val]
  exact ⟨hx,ht.le⟩

end CQC.Hidden.Cert
