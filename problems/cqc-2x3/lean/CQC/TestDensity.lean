import CQC.TestCompensation
import CQC.TestWeights

/-! Pointwise identity between the compensated spectral density and the
sum of the nonnegative logarithmic remainders. This also proves the
integrability of the latter without selecting a measurable eigenbasis. -/
noncomputable section
namespace CQC.Testing
open Matrix Finset CQC.Cover.Physical Real
open scoped Matrix ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def logSum (d : ι → ℝ) (s : ℝ) := ∑ i, log (d i+s)

theorem total_eq {M : Mat ι} {U : Frame ι} {d : ι → ℝ}
    (h : Resolves M U d) (s : ℝ) :
    total d s = Fintype.card ι * log (1+s) - logSum d s +
      ((trace M).re - Fintype.card ι) / (1+s) := by
  simp only [total,compensation,logSum,sum_add_distrib,← sum_div,sum_sub_distrib,
    resolved_trace h,sum_const,card_univ,nsmul_eq_mul,mul_one]

theorem log_factor {C L : Mat ι} {U V W : Frame ι} {d e r : ι → ℝ}
    (h : Resolves C U d) (hd : ∀ i, 0 < d i) {s : ℝ} (hs : 0 ≤ s)
    (hv : Resolves (C+L) V e) (hp : (C+L).PosDef)
    (hw : Resolves (scaled U d L s) W r) :
    logSum e s = logSum d s + logSum r 1 := by
  have he (i : ι) : 0 < e i+s := add_pos_of_pos_of_nonneg (strict_spectrum hp hv i) hs
  have hr (i : ι) : 0 < r i+1 := strict_spectrum (label_pd h hd hs hp) (shifted hw 1) i
  have hc (i : ι) := add_pos_of_pos_of_nonneg (hd i) hs
  have e := congrArg Real.log (label_product h hd hs hv hw)
  rw [Real.log_mul (prod_pos fun i _ => hc i).ne' (prod_pos fun i _ => hr i).ne',
    Real.log_prod _ _ (fun i _ => (he i).ne'),Real.log_prod _ _ (fun i _ => (hc i).ne'),
    Real.log_prod _ _ (fun i _ => (hr i).ne')] at e
  exact e

omit [DecidableEq ι] in
theorem rem_sum {r : ι → ℝ} (hr : ∀ i, r i^2 < 1) :
    ∑ i, remLog (r i) =
      (-(logSum r 1 + logSum (fun i => -r i) 1) - ∑ i, r i^2)/2 := by
  have he (i : ι) : log (1-r i^2) = log (r i+1) + log (-r i+1) := by
    rw [show 1-r i^2 = (r i+1)*(-r i+1) by ring]
    exact Real.log_mul (by nlinarith only [hr i]) (by nlinarith only [hr i])
  simp only [remLog,he,← sum_div,sum_sub_distrib,sum_neg_distrib,logSum,sum_add_distrib]

theorem density_eq {C L : Mat ι} {U V W H : Frame ι} {d a b r : ι → ℝ}
    (h : Resolves C U d) (h1 : Resolves (C+L) V a) (h2 : Resolves (C+ -L) W b)
    (hc : C.PosDef) (hp : (C+L).PosDef) (hm : (C+ -L).PosDef) (hl : L.IsHermitian)
    {s : ℝ} (hs : 0 ≤ s) (hw : Resolves (scaled U d L s) H r) :
    density d a b (coordinates U L) s = ∑ i, remLog (r i) := by
  have hd := strict_spectrum hc h
  have hw' : Resolves (scaled U d (-L) s) H (fun i => -r i) := by
    rw [scaled_neg]; exact neg_resolves hw
  rw [rem_sum (scaled_open h hd hs hp hm hw),scaled_second U hd hl hs hw,density,
    total_eq h1,total_eq h2,total_eq h,trace_add,trace_add,trace_neg,
    Complex.add_re,Complex.add_re,Complex.neg_re,
    log_factor h hd hs h1 hp hw,log_factor h hd hs h2 hm hw']
  ring

end CQC.Testing
