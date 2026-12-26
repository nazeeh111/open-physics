import CQC.TestDensity
import CQC.TestProfile
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Binary testing and the entropy loss after removing the quadratic
term, following the integral argument of Frenkel. We sum finitely many
tests first and use dominated convergence on the shift variable. A basis
at each shift is used only to prove pointwise real identities. -/
noncomputable section
namespace CQC.Testing
open Matrix Finset MeasureTheory Filter Topology CQC.Cover.Physical
open scoped Matrix ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sampled_density {C L : Mat ι} {U V W : Frame ι} {d a b : ι → ℝ}
    (h : Resolves C U d) (h1 : Resolves (C+L) V a) (h2 : Resolves (C+ -L) W b)
    (hc : C.PosDef) (hp : (C+L).PosDef) (hm : (C+ -L).PosDef) (hl : L.IsHermitian)
    {s : ℝ} (hs : 0 ≤ s) :
    (∀ n, ‖sample C L n s‖ ≤ density d a b (coordinates U L) s) ∧
    Tendsto (fun n => sample C L n s) atTop (𝓝 (density d a b (coordinates U L) s)) := by
  have hd := strict_spectrum hc h
  have hw := resolves_spec (scaled_hermitian U d hl s)
  have hr := scaled_open h hd hs hp hm hw
  rw [density_eq h h1 h2 hc hp hm hl hs hw]
  simp_rw [sample_eq h hd hc.isHermitian hl hs hw]
  constructor
  · intro n
    have hn : 0 ≤ ∑ i, stairs n |spectrum (scaled U d L s) i| :=
      sum_nonneg fun i _ => (stairs_bounds (hr i) n).1
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    exact sum_le_sum fun i _ => (stairs_bounds (hr i) n).2
  exact tendsto_finset_sum univ (fun i _ => stairs_limit (hr i))

theorem representation {C L : Mat ι} {U : Frame ι} {d : ι → ℝ}
    (hc : C.PosDef) (hp : (C+L).PosDef) (hm : (C+ -L).PosDef)
    (hl : L.IsHermitian) (h : Resolves C U d) :
    Tendsto (sumTests C L) atTop (𝓝 (loss C L U d)) := by
  let a := spectrum (C+L)
  let b := spectrum (C+ -L)
  have h1 : Resolves (C+L) hp.isHermitian.eigenvectorUnitary a := resolves_spec hp.isHermitian
  have h2 : Resolves (C+ -L) hm.isHermitian.eigenvectorUnitary b := resolves_spec hm.isHermitian
  have hh := fun s (hs : 0 ≤ s) => sampled_density h h1 h2 hc hp hm hl hs
  obtain ⟨hi,he⟩ := density_integral h h1 h2 hc hp hm
  have bound (n : ℕ) : ∀ᵐ s ∂volume.restrict (Set.Ioi (0:ℝ)),
      ‖sample C L n s‖ ≤ density d a b (coordinates U L) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (hh s (le_of_lt hs)).1 n
  have lim : ∀ᵐ s ∂volume.restrict (Set.Ioi (0:ℝ)),
      Tendsto (fun n => sample C L n s) atTop (𝓝 (density d a b (coordinates U L) s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (hh s (le_of_lt hs)).2
  have e := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Set.Ioi (0:ℝ))) (F := sample C L)
    (f := density d a b (coordinates U L)) _
    (fun n => (sample_integral C L n).1.aestronglyMeasurable) hi bound lim
  simpa only [fun n => (sample_integral C L n).2,he] using e

theorem comparison {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C L : Mat ι} {U : Frame ι} {d : ι → ℝ}
    {D N : Mat κ} {V : Frame κ} {e : κ → ℝ}
    (hc : C.PosDef) (hp : (C+L).PosDef) (hm : (C+ -L).PosDef)
    (hl : L.IsHermitian) (h : Resolves C U d)
    (hd : D.PosDef) (h1 : (D+N).PosDef) (h2 : (D+ -N).PosDef)
    (hn : N.IsHermitian) (hV : Resolves D V e)
    (tests : ∀ t ∈ Set.Ioo (0:ℝ) 1, test D N t ≤ test C L t) :
    loss D N V e ≤ loss C L U d :=
  le_of_tendsto_of_tendsto' (representation hd h1 h2 hn hV)
    (representation hc hp hm hl h) (sumTests_mono tests)

end CQC.Testing
