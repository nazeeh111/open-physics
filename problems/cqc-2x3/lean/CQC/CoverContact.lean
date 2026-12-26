import CQC.CoverRises

/-! Two interior contacts in the ordered sector with the same ordered slope coincide. -/

noncomputable section
namespace CQC.Cover.Support
open Set Filter Topology MeasureTheory

def Contact (p q a b : ℝ) : Prop :=
  0 < a ∧ a < b ∧ a^2+b^2 < 1 ∧
  slope (a^2+b^2) a = p ∧ slope (a^2+b^2) b = q

variable {p q a b x z : ℝ}

theorem Contact.deep (h : Contact p q a b) (hp : p ≤ q) :
    1/2 < depth (a^2+b^2) := by
  apply depth_of_order h.1 h.2.1 h.2.2.1
  rw [h.2.2.2.1,h.2.2.2.2]
  exact hp

theorem Contact.grows (h : Contact p q a b) (hp : p ≤ q) :
    StrictMonoOn (slope (a^2+b^2)) (Icc 0 a) := by
  have x0 := h.1
  obtain ⟨ha,he⟩ := below_one (a := a)
    (by nlinarith only [h.2.1,x0]) h.2.2.1 (h.deep hp) (by positivity)
  exact growth ha he

theorem Contact.no_shorter (h : Contact p q a b) (g : Contact p q x z) (hp : p ≤ q) :
    x^2+z^2 ≤ a^2+b^2 := by
  by_contra! hlt
  have ha := h.1
  have hb := ha.trans h.2.1
  have hx := g.1
  have hz := hx.trans g.2.1
  have h0 : 0 < a^2+b^2 := by positivity
  have hx' : x < a := by
    by_contra! he
    have h1 : slope (a^2+b^2) a < slope (x^2+z^2) a :=
      sub_lt_sub_right (mul_lt_mul_of_pos_left (H_lt h0 hlt g.2.2.1) ha) (A a)
    have h2 := (g.grows hp).monotoneOn ⟨ha.le,he⟩ ⟨hx.le,le_rfl⟩ he
    exact (h1.trans_le h2).ne (h.2.2.2.1.trans g.2.2.2.1.symm)
  have m : Strip (a^2+b^2) (x^2+z^2) x a p :=
    ⟨h0,g.2.2.1,hlt,hx,hx',by nlinarith only [ha,h.2.1],h.deep hp,
      h.2.2.2.1,g.2.2.2.1⟩
  obtain ⟨u,hu⟩ := m.select
  have e := m.rises hu
  obtain ⟨u1,u2⟩ := m.ends hu
  unfold secondSlope other at e
  rw [u1,u2,add_sub_cancel_left,add_sub_cancel_left,Real.sqrt_sq hb.le,Real.sqrt_sq hz.le,
    h.2.2.2.2,g.2.2.2.2] at e
  exact lt_irrefl _ e

theorem Contact.unique (h : Contact p q a b) (g : Contact p q x z) (hp : p ≤ q) :
    a = x ∧ b = z := by
  have e := le_antisymm (g.no_shorter h hp) (h.no_shorter g hp)
  have ha := h.1
  have hx := g.1
  have e1 : a = x := by
    rcases le_total x a with h'|h'
    · apply (h.grows hp).injOn (right_mem_Icc.mpr ha.le) ⟨hx.le,h'⟩
      rw [h.2.2.2.1,e,g.2.2.2.1]
    · apply (g.grows hp).injOn ⟨ha.le,h'⟩ (right_mem_Icc.mpr hx.le)
      rw [g.2.2.2.1,← e,h.2.2.2.1]
  rw [e1] at e
  exact ⟨e1,by nlinarith only [e,ha.trans h.2.1,hx.trans g.2.1]⟩

end CQC.Cover.Support
