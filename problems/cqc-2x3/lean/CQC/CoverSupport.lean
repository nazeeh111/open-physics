import CQC.CoverPole
import CQC.CoverBoundaryRay

/-! The unique interior minimizer gives global support, including equal means. -/

noncomputable section
namespace CQC.Cover.Support
open Set Filter Topology MeasureTheory

variable {p q a b x z : ℝ}

theorem Low.symmetric (h : Low p q a b) : Low q p b a := by
  refine ⟨by rw [add_comm];exact h.1,fun x z hd => ?_⟩
  have g := h.2 z x (by rw [add_comm];exact hd)
  rw [surface_swap a,surface_swap z] at g
  linarith only [g]

theorem Low.partial (h : Low p q a b) (hs : 0 < a^2+b^2) (hd : a^2+b^2 < 1) :
    slope (a^2+b^2) a = p := by
  let f (u : ℝ) := surface u b-p*u-q*b
  have hm : IsLocalMin f a := by
    have h1 : ContinuousAt (fun u : ℝ => u^2+b^2) a := by fun_prop
    have h2 : ∀ᶠ u in 𝓝 a, u^2+b^2 < 1 := h1.eventually_lt continuousAt_const hd
    exact h2.mono (fun u hu => h.2 u b hu.le)
  have hf : HasDerivAt f (slope (a^2+b^2) a-p) a := by
    simpa only [f,mul_one] using
      (((surface_partial hs hd).sub ((hasDerivAt_id' a).const_mul p)).sub_const (q*b))
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero hf)

theorem Low.contact (h : Low p q a b) (hp : 0 < p) (hq : p < q) :
    Contact p q a b := by
  have ha := h.first_pos hp hq
  have hb := ha.trans_le (h.ordered hp hq).2
  have hi := h.inside ha hb
  have hs : 0 < a^2+b^2 := by positivity
  have hx := h.partial hs hi
  have hz := h.symmetric.partial (by positivity) (by rw [add_comm];exact hi)
  rw [add_comm (b^2)] at hz
  have hab : a < b := by
    apply lt_of_le_of_ne (h.ordered hp hq).2
    intro eq
    subst b
    exact hq.ne (hx.symm.trans hz)
  exact ⟨ha,hab,hi,hx,hz⟩

theorem Contact.low (h : Contact p q x z) (hp : 0 < p) (hq : p < q) : Low p q x z := by
  obtain ⟨a,b,l⟩ := low_exists p q
  obtain ⟨rfl,rfl⟩ := h.unique (l.contact hp hq) hq.le
  exact l

/-- A global affine minorant for the mixed binary entropy. -/
def Supports (x z : ℝ) := ∀ a b : ℝ, a^2+b^2 ≤ 1 →
  surface x z+slope (x^2+z^2) x*(a-x)+slope (x^2+z^2) z*(b-z) ≤ surface a b

theorem supports_strict (hx : 0 < x) (hz : x < z) (hd : x^2+z^2 < 1)
    (h : Geometry.positive x z) : Supports x z := by
  have m : Contact (slope (x^2+z^2) x) (slope (x^2+z^2) z) x z :=
    ⟨hx,hz,hd,rfl,rfl⟩
  have q := m.low (slope_pos hx (by nlinarith only [hx.trans hz]) hd)
    (slope_strict hx hz hd h)
  intro a b hg
  linarith only [q.2 a b hg]

theorem supports_reverse (h : Supports x z) : Supports z x := by
  intro a b hg
  have q := h b a (by rwa [add_comm])
  rw [surface_swap x,surface_swap b,add_comm (x^2)] at q
  linarith only [q]


theorem positive_reverse (h : Geometry.positive x z) : Geometry.positive z x := by
  have hd (t : ℝ) : Plane.denom (z^2) (x^2) t = Plane.denom (x^2) (z^2) t := by
    unfold Plane.denom
    ring
  have eq : z^2+x^2+z*x=x^2+z^2+x*z := by ring
  simp only [Geometry.positive,Plane.signIntegral,Plane.kernel,hd,eq] at h ⊢
  exact h

theorem continuous_slope (hs : 0 < x^2+z^2) (hd : x^2+z^2 < 1) (hz : 0 ≤ z) :
    ContinuousAt (fun b : ℝ => slope (x^2+b^2) x) z ∧
    ContinuousAt (fun b : ℝ => slope (x^2+b^2) b) z := by
  have hc : ContinuousAt (fun b : ℝ => H (x^2+b^2)) z :=
    (deriv_H hs hd).continuousAt.comp (f := fun b : ℝ => x^2+b^2) (by fun_prop)
  have hz' : z < 1 := by nlinarith [sq_nonneg x]
  exact ⟨(continuousAt_const.mul hc).sub continuousAt_const,
    (continuousAt_id.mul hc).sub (hasDeriv_A hz hz').continuousAt⟩

theorem supports_diag (hx : 0 < x) (hd : x^2+x^2 < 1)
    (hs : Geometry.positive x x) : Supports x x := by
  intro a b hg
  have hcont : ContinuousAt (fun z => surface x z) x :=
    (continuous_surface.comp (continuous_const.prodMk continuous_id')).continuousAt
  obtain ⟨h1,h2⟩ := continuous_slope (by positivity : 0 < x^2+x^2) hd hx.le
  have hc : ContinuousAt (fun z : ℝ =>
      surface x z+slope (x^2+z^2) x*(a-x)+slope (x^2+z^2) z*(b-z)) x :=
    (hcont.add (h1.mul continuousAt_const)).add
      (h2.mul (continuousAt_const.sub continuousAt_id))
  apply le_of_tendsto (hc.continuousWithinAt (s := Ioi x)).tendsto
  have hm : ∀ᶠ z in 𝓝 x, x^2+z^2 < 1 :=
    (show ContinuousAt (fun z : ℝ => x^2+z^2) x by fun_prop).eventually_lt continuousAt_const hd
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hm] with z hz h
  exact supports_strict hx hz h
    (Plane.supporting_region hx.le hx.le le_rfl (le_of_lt hz) h hs) a b hg

theorem supports (hx : 0 < x) (hz : 0 < z) (hd : x^2+z^2 < 1)
    (hs : Geometry.positive x z) : Supports x z := by
  rcases lt_trichotomy x z with h|h|h
  · exact supports_strict hx h hd hs
  · subst z; exact supports_diag hx hd hs
  exact supports_reverse (supports_strict hz h (by rwa [add_comm]) (positive_reverse hs))

end CQC.Cover.Support
