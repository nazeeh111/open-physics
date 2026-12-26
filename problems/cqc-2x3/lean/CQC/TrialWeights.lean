import CQC.TrialMoments

/-! Integrating a quadratic form on a centered quadratic polynomial.
The odd part uses the fifth moment even though it vanishes. -/
noncomputable section
namespace CQC.Testing.Trial

def form (a b c s t u r : ℝ) :=
  a + b*r^2 + c*second r^2 + s*r + t*second r + u*r*second r

theorem form_mean (a b c s t u : ℝ) :
    Avg (form a b c s t u) (a+b/3+4*c/45) := by
  apply (avg_poly (a+c/9-t/3) (s-u/3) (b-2*c/3+t) u c 0).replace
  · intro r
    unfold form second
    ring
  ring

theorem odd_mean (a b c s t u : ℝ) :
    Avg (fun r => r*form a b c s t u r) (s/3+4*u/45) := by
  apply (avg_poly 0 (a+c/9-t/3) (s-u/3) (b-2*c/3+t) u c).replace
  · intro r
    unfold form second
    ring
  ring

theorem affinity (a b c : ℝ) :
    Avg (fun r => a+r*b+second r*c) a := by
  apply (((avg_const a).add (avg_first.smul b)).add (avg_second_zero.smul c)).replace
  · intro r; ring
  ring

theorem residue {z : ℝ} (hz : z^2 < 1) (a b c : ℝ) :
    Avg (fun r => r/(1+r*z)*(a+r*b+second r*c)) (-z*d z*a+d z*b+e z*c) := by
  apply ((((avg_r hz).smul a).add ((avg_rr hz).smul b)).add ((avg_cross hz).smul c)).replace
  · intro r; ring
  ring

theorem recip_total {z : ℝ} (hz : z^2 < 1) (a : ℝ) :
    Avg (fun r => a/(1+r*z)) (a*MomentLift.H z) :=
  ((avg_recip hz).smul a).replace (fun _ => by ring) rfl

end CQC.Testing.Trial
