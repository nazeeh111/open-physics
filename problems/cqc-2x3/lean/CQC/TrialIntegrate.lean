import CQC.TrialBlocks
import CQC.TrialBound

/-! Fold the two off-diagonal blocks into one trial. We can choose a
different trial matrix at every parameter value. Only the scalar lower
bound needs to be integrable. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix MeasureTheory CQC.Testing
open scoped Matrix ComplexOrder

def halfPrice (X : Mat AB) (H : Mat B) (t : ℝ) :=
  2*expect (star (part X 0 1)) H -
  t*expect (part X 0 0) (H*star H) - (1-t)*expect (part X 1 1) (star H*H)

theorem packed_price {X : Mat AB} (h : X.IsHermitian) (U V : Mat B) (t : ℝ) :
    Trial.price (Testing.erase Prod.fst X) (X-Testing.erase Prod.fst X) (pack U V) t =
    halfPrice X U t + halfPrice X V (1-t) := by
  rw [Trial.price,pack_pair h,pack_left,pack_right,halfPrice,halfPrice]
  ring

theorem folded_average {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, f t + f (1-t) ≤ 2*g t) :
    (∫ t in (0:ℝ)..1, f t) ≤ ∫ t in (0:ℝ)..1, g t := by
  have hr : IntervalIntegrable (fun t => f (1-t)) volume 0 1 := by
    simpa only [sub_zero,sub_self] using (hf.comp_sub_left 1).symm
  have a : IntervalIntegrable (fun t => f t + f (1-t)) volume 0 1 := hf.add hr
  have q := intervalIntegral.integral_mono_on zero_le_one a (hg.const_mul 2) h
  rw [intervalIntegral.integral_add hf hr,intervalIntegral.integral_comp_sub_left,
    sub_zero,sub_self,intervalIntegral.integral_const_mul] at q
  linarith only [q]

theorem folded_trial {X : Mat AB} (hx : X.PosDef)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (test : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ H : Mat B, f t ≤ 2*halfPrice X H t) :
    (∫ t in (0:ℝ)..1, f t) ≤ quadratic (Testing.erase Prod.fst X) (X - Testing.erase Prod.fst X) := by
  let C := Testing.erase Prod.fst X
  have hc : C.PosDef := erase_pd _ hx
  have h := canonical hc.isHermitian
  have hd := strict_spectrum hc h
  have hL : (X-C).IsHermitian := hx.isHermitian.sub hc.isHermitian
  have hp : (C+(X-C)).PosDef := by rw [show C+(X-C) = X by abel]; exact hx
  have hm : (C+ -(X-C)).PosDef := by
    rw [show C+ -(X-C) = coordinates (reflection Prod.fst) X from erase_reflected _ X]
    exact frame_pd _ hx
  obtain ⟨a,b⟩ := Trial.curve_integral hd (coordinates hc.isHermitian.eigenvectorUnitary (X-C))
  change _ ≤ quadratic C (X-C)
  rw [quadratic_eq hc hp hm hL h,← b]
  apply folded_average hf a
  intro t ht
  obtain ⟨U,hu⟩ := test t ht
  obtain ⟨V,hv⟩ := test (1-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have h1 := Trial.pointwise h hd hL (pack U V) ht
  have h2 : halfPrice X U t + halfPrice X V (1-t) ≤
      Trial.curve hc.isHermitian.eigenvalues (coordinates hc.isHermitian.eigenvectorUnitary (X-C)) t :=
    (packed_price hx.isHermitian U V t).symm.trans_le h1
  linarith only [h2,hu,hv]

end CQC.Cover.Physical.Bloch
