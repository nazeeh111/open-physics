import CQC.ScaleCone
import CQC.ScalePivot

/-! The bounded and unrestricted rescaling operations on individual
qutrit comparisons. The moment argument includes the face a = 0. -/
noncomputable section
namespace CQC.Cover.Boxes
open Matrix CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Testing CQC.Testing.Trial
open scoped Matrix ComplexOrder

theorem rescale_augmented (C U V : Mat B) (N D : Coeff) (θ a b : ℝ) :
    augmented C (a • U) (b • V) N D θ =
      augmented C U V (rescale N a b) (rescale D a b) (θ*a^2*b^2) := by
  rw [augmented,augmented,rescale_core,trace_scale,skew_scale]
  ring

theorem augmented_weights (C U V : Mat B) (N D : Coeff) (θ a b d : ℝ) :
    augmented C U V (weights N a b d) (weights D a b d) (d*θ) =
      a * core C U V (slice N 0) (slice D 0) +
      b * core C U V (slice N 1) (slice D 1) +
      d * augmented C U V (slice N 2) (slice D 2) θ := by
  rw [augmented,augmented,core_weights]
  ring

theorem weight_cone {C U V : Mat B} {N D : Coeff} {θ a b d : ℝ}
    (hn : sparse N) (hd : sparse D)
    (hc : ∀ r : ℝ, 0 ≤ augmented C (r • U) V N D θ) (ha : 0 ≤ a)
    (he : 0 ≤ d) (hb : b^2 ≤ a*d) :
    0 ≤ augmented C U V (weights N a b d) (weights D a b d) (d*θ) := by
  rw [augmented_weights]
  refine quadratic_cone ?_ ha he hb
  intro r
  have h := rescale_augmented C U V N D θ r 1
  rw [one_smul,by_degree hn,by_degree hd,one_pow,mul_one,mul_comm θ,
    augmented_weights,one_mul] at h
  rw [mul_comm r _,mul_comm (r^2) _] at h
  exact (hc r).trans_eq h

theorem likelihood_scale (Y : Frame B) (w : B → ℝ) (a : ℝ) :
    likelihood Y (fun i => a*w i) = a • likelihood Y w := by
  apply coordinates_injective Y
  have he (H : Mat B) : coordinates Y (a • H) = a • coordinates Y H := by
    rw [coordinates,Matrix.mul_smul,Matrix.smul_mul,coordinates]
  rw [he,likelihood,likelihood,coordinates_inFrame,coordinates_inFrame]
  ext i j : 1
  by_cases h : i = j
  · subst j
    simp [diagR,Complex.real_smul]
  simp [diagR,diagonal_apply,h]

def Band (d e : ℝ) (f : B → ℝ) := ∀ i, -1-d-e ≤ f i ∧ f i ≤ 1-d+e

def Comparison (N D : Coeff) (θ : ℝ) (A B' : (B → ℝ) → Prop) : Prop :=
  ∀ {X Y : Frame B}, unbiased X Y → ∀ {C : Mat B}, C.PosSemidef → trace C = 1 →
    ∀ a b : B → ℝ, A a → B' b →
    expect C (likelihood X a) = 0 → expect C (likelihood Y b) = 0 →
    0 ≤ augmented C (likelihood X a) (likelihood Y b) N D θ

theorem bounded_transfer {C : Mat B} {X Y : Readout} {x z : ℝ}
    (hc : Legal C X Y x z) (hx : 0 ≤ x) (hx' : x < 1) (hz : 0 ≤ z) (hz' : z < 1)
    {N D : Coeff} {d f e : ℝ} (p : Pivot d e) (q : Pivot f e)
    (h : Comparison N D 0 (Band d e) (Band f e)) :
    0 ≤ core C X.op Y.op (rescale N (p.factor x) (q.factor z))
      (rescale D (p.factor x) (q.factor z)) := by
  have he := h hc.frames hc.state hc.mass (fun i => p.factor x*X.score i)
    (fun i => q.factor z*Y.score i) (fun i => p.contains hx hx' (hc.size1 i))
    (fun i => q.contains hz hz' (hc.size2 i))
  rw [likelihood_scale,likelihood_scale] at he
  change expect C (p.factor x • X.op) = 0 → expect C (q.factor z • Y.op) = 0 →
    0 ≤ augmented C (p.factor x • X.op) (q.factor z • Y.op) N D 0 at he
  simpa only [augmented,rescale_core,zero_mul,add_zero] using
    he (by rw [exp_scale,hc.mean1,mul_zero]) (by rw [exp_scale,hc.mean2,mul_zero])

theorem unbounded_transfer {C : Mat B} {X Y : Readout} {x z : ℝ}
    (hc : Legal C X Y x z) (hz : 0 ≤ z) (hz' : z < 1) {N D : Coeff} {d θ a b r : ℝ}
    (p : Pivot d 0) (h : Comparison N D θ (fun _ => True) (Band d 0))
    (hn : sparse N) (hd : sparse D)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hb : b^2 ≤ a*r) :
    let t := p.factor z
    0 ≤ augmented C (normal X x) Y.op (weights (rescale N 1 t) a b r)
      (weights (rescale D 1 t) a b r) (r*(θ*t^2)) := by
  dsimp only
  apply weight_cone (sparse_rescale hn _ _) (sparse_rescale hd _ _) _ ha hr hb
  intro w
  have he := h hc.frames hc.state hc.mass (fun i => (w*x⁻¹)*X.score i)
    (fun i => p.factor z*Y.score i) trivial (fun i => p.contains hz hz' (hc.size2 i))
  rw [likelihood_scale,likelihood_scale,← smul_smul] at he
  change expect C (w • normal X x) = 0 → expect C (p.factor z • Y.op) = 0 →
    0 ≤ augmented C (w • normal X x) (p.factor z • Y.op) N D θ at he
  have ht := he (by rw [normal,exp_scale,exp_scale,hc.mean1,mul_zero,mul_zero])
    (by rw [exp_scale,hc.mean2,mul_zero])
  have hscale := rescale_augmented C (w • normal X x) Y.op N D θ 1 (p.factor z)
  rw [one_smul,one_pow,mul_one] at hscale
  exact ht.trans_eq hscale

end CQC.Cover.Boxes
