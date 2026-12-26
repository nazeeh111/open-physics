import CQC.VerticalIntegral
import CQC.TrialSupport
import CQC.CoverDisk

/-! The disk-coordinate normalization for the actual entropy
function. The proof uses the integral layers, without formal division
by a score or differentiation at the boundary. -/
noncomputable section
namespace CQC.Cover.Vertical
open MeasureTheory CQC.MomentLift CQC.Hidden CQC.Cover.Physical.Bloch

theorem integrate_K {s b : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b) (hd : s+b < 1) :
    s*b*K s b = energy (s+b) - energy b - energy s - c*s*(f b-1) := by
  have hm : b+s < 1 := by rwa [add_comm]
  have ha : 0+s < 1 := by linarith
  have hi : Integrable (Hidden.layer b s) law := (cont_layer hb hs hm).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (Hidden.layer 0 s) law := (cont_layer le_rfl hs ha).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have eq : (fun p : UnitParam => s*b*D (p.val*s) b) =
      fun p => Hidden.layer b s p - Hidden.layer 0 s p - c*s*(f b-1) := by
    funext p
    rw [mul_assoc,normalize_D (mul_nonneg p.property.1 hs) hb (inside hs hd p),
      Hidden.layer,Hidden.layer,zero_add,add_comm b]
    ring
  have ez : energy 0 = 0 := by simp [energy,g]
  have hi' : Integrable (fun p => Hidden.layer b s p - Hidden.layer 0 s p) law := hi.sub hj
  rw [K,← integral_const_mul,eq,integral_sub hi' (integrable_const _),
    integral_sub hi hj,integral_layer hb hs hm,integral_layer le_rfl hs ha,
    zero_add,ez,add_comm b]
  simp

theorem normalized_cost {u v : ℝ} (hd : u^2+v^2 < 1) :
    corrected (79/100) u v = u^2*v^2*K (u^2) (v^2) := by
  rw [integrate_K (sq_nonneg _) (sq_nonneg _) hd,corrected,Plane.phi,
    scalar u,scalar v,c]
  ring

structure Shape where
  X : ℝ
  Z : ℝ
  h : ℝ
  q : ℝ
  p₁ : ℝ
  pi : ℝ → ℝ

namespace Shape

variable (S : Shape)

def P (a : ℝ) := a^2*S.Z^2*S.pi a
def p (a : ℝ) := S.Z*a*(S.p₁+S.q*a)
def delta := S.X*(S.h*W (S.X^2) (S.Z^2)+S.q)-S.p₁
def T (u : ℝ) :=
  u*(S.h*S.X*W (S.X^2) (S.Z^2)+S.q*(u-S.X))-S.delta*(u-S.X)
def B (u : ℝ) :=
  2*S.T u-S.h*S.X^2*K (S.X^2) (S.Z^2)-2*S.h*S.X*D (S.X^2) (S.Z^2)*(u-S.X)-
    (u-S.X)^2*S.pi (u-S.X)
def E (u y : ℝ) := vertical S.h (u^2) (K (u^2) (S.Z^2*y^2)) y (S.T u) (S.B u)
def first := 2*S.h*S.X*S.Z^2*D (S.X^2) (S.Z^2)
def second := 2*S.h*S.Z*S.X^2*W (S.X^2) (S.Z^2)

theorem identity (hd : S.X^2+S.Z^2 < 1) (u y : ℝ) (he : u^2+S.Z^2*y^2 < 1) :
    S.h*corrected (79/100) u (S.Z*y) -
      (S.h*corrected (79/100) S.X S.Z + S.first*(u-S.X)+S.second*(S.Z*y-S.Z) +
        S.P (u-S.X) + 2*S.p (u-S.X)*(S.Z*y-S.Z)) = S.Z^2*S.E u y := by
  have hv : u^2+(S.Z*y)^2 < 1 := by rwa [mul_pow]
  rw [normalized_cost hv,normalized_cost hd,mul_pow]
  have eq := contact S.h S.X u (K (u^2) (S.Z^2*y^2)) (K (S.X^2) (S.Z^2))
    (D (S.X^2) (S.Z^2)) (W (S.X^2) (S.Z^2)) S.q S.p₁ (S.pi (u-S.X)) y
  dsimp only at eq
  rw [E,B,T,delta,eq,first,second,P,p]
  ring

theorem sufficient (hz : 0 < S.Z) (hd : S.X^2+S.Z^2 < 1)
    (h : ∀ u y : ℝ, u^2+S.Z^2*y^2 < 1 → 0 ≤ S.E u y) :
    Supports (79/100) S.h S.X S.Z S.P S.p := by
  refine ⟨S.first,S.second,fun u v he => ?_⟩
  have e : S.Z*(v/S.Z) = v := mul_div_cancel₀ _ hz.ne'
  have hu : u^2+S.Z^2*(v/S.Z)^2 < 1 := by rwa [← mul_pow,e]
  have hn := mul_nonneg (sq_nonneg S.Z) (h u _ hu)
  rw [← S.identity hd u _ hu,e] at hn
  exact sub_nonneg.mp hn

end Shape
end CQC.Cover.Vertical
