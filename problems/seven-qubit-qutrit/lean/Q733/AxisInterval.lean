import Q733.GramCubic
import Q733.AxisSchur
import Q733.OddAxes
import Mathlib.Data.Real.Sqrt

/-! Scalar assembly of the sharp lower bound. The input is the spectrum
and the scalar identities and inequalities of the paper. Construction
of the axes from a complex eigenvector, the diagonal estimate, the
odd-sign expectation and the moment certificates remain external. -/
namespace Q733.AxisInterval
noncomputable section
open Finset
set_option maxHeartbeats 1000000

theorem centered (y : Fin 6 → ℝ) {h z W : ℝ}
    (hsum : ∑ i, y i = h) (hsq : ∑ i, (y i)^2 = 2*z-h^2)
    (hcube : ∑ i, (y i)^3 = h^3 + W) :
    let V := 2*z-(7/6)*h^2
    0 ≤ V ∧ (35/36)*h^3+(7/6)*0.76*h^2+(0.76-h/2)*V -
      ((4/5)*Real.sqrt (5*V/6))*V ≤ 1.52*z-W := by
  intro V
  let e : Fin 6 → ℝ := fun i => y i - h/6
  have he : ∑ i, e i = 0 := by
    unfold e
    rw [sum_sub_distrib,hsum]
    norm_num
    ring
  have sq (i : Fin 6) : (e i)^2 = (y i)^2 - (h/3)*y i + h^2/36 := by
    unfold e
    ring
  have he2 : ∑ i, (e i)^2 = V := by
    rw [sum_congr rfl (fun i _ => sq i),sum_add_distrib,sum_sub_distrib,← mul_sum,hsum,hsq]
    norm_num [V]
    ring
  have hv : 0 ≤ V := he2 ▸ (sum_nonneg (s := univ)
    (fun i (_ : i ∈ univ) => sq_nonneg (e i)))
  refine ⟨hv, ?_⟩
  have hl : 6 * (Real.sqrt (5*V/6))^2 = 5*V := by
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hv) (by norm_num))]
    ring
  have calc3 := OddAxes.centered_cubic e he he2 (Real.sqrt_nonneg _) hl
  have cub (i : Fin 6) :
      (e i)^3 = (y i)^3 - (h/2)*(y i)^2 + (h^2/12)*y i - h^3/216 := by
    unfold e
    ring
  rw [sum_congr rfl (fun i _ => cub i),sum_sub_distrib,sum_add_distrib,
      sum_sub_distrib,← mul_sum,← mul_sum,hsum,hsq,hcube] at calc3
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at calc3
  norm_num only [Nat.cast_ofNat] at calc3
  unfold V at *
  linarith only [calc3]

theorem sharp_lower (y : Fin 6 → ℝ) (t : Fin 7 → ℝ)
    {r μ h z a p j W m : ℝ}
    (ha : 0 ≤ a) (ha' : a < 0.135405) (hh : 0 ≤ h)
    (hp : 0 ≤ p) (hp' : p ≤ a) (hs : 0 ≤ h*p+j)
    (haxis : (7/6)*a+z < 5/9)
    (hmixed : 4.7*a-2*p+1.52*z-W-2.7*j < 1.4279)
    (hreal : r^2 ≤ μ^2+2*(a-p))
    (hschur : μ*(μ-h) ≤ p-(2/3)*(h*p+j))
    (hsum : ∑ i, y i = h) (hsq : ∑ i, (y i)^2 = 2*z-h^2)
    (hcube : ∑ i, (y i)^3 = h^3+W)
    (ht : ∀ i, 0 ≤ t i) (htsum : ∑ i, t i = m)
    (htsq : ∑ i, (t i)^2 = 1) (hm : 0 < m)
    (hodd : 1 ≤ 7-h*m^2+0.55*(7-m^2))
    (hdiag : 49*h^2/36*((∑ i, (t i)^4)-1/7) ≤ 2*z-(7/6)*h^2) :
    0.1 < 1-r := by
  by_contra! hn
  have hμ : 0.81 ≤ μ^2+2*(a-p) := by
    have hr : 0.9 ≤ r := by linarith only [hn]
    nlinarith only [hr,hreal]
  have h2 := OddAxes.schur_refinement hμ hschur
  have hc : 0.81 ≤ h^2+2*a := by linarith only [h2,hs]
  have hh' : 0.73 ≤ h := by
    by_contra! he
    linarith only [hc,ha',mul_pos (sub_pos.mpr he) (show 0 < 0.73+h by linarith only [hh])]
  let V := 2*z-(7/6)*h^2
  let u := (4/5)*Real.sqrt (5*V/6)
  have hv : 0 ≤ V ∧ (35/36)*h^3+(7/6)*0.76*h^2+(0.76-h/2)*V-u*V ≤ 1.52*z-W :=
    centered y hsum hsq hcube
  have hu : u^2 = (8/15)*V := by
    unfold u
    rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hv.1) (by norm_num))]
    ring
  have hmax : V ≤ 0.167 := by unfold V; linarith only [haxis,hc]
  have hn4 := AxisSchur.fourth_power univ t m (fun i _ => ht i) hm htsum htsq
  have hs0 : 0 ≤ ∑ i, (t i)^4 := sum_nonneg (fun i _ => pow_nonneg (ht i) 4)
  have hg := OddAxes.variance_gain ha hh' hc hodd hs0 hn4 hdiag hv.1 hmax hu
  exact OddAxes.odd_contradiction ha hh' hp hp' hs h2 hv.1 hmax hg hv.2 hmixed

theorem bounds {l r x : ℝ} (hl : 0.1 < 1-l) (hr : r^2 < 0.87^2)
    (hx : -l ≤ x) (hx' : x ≤ r) :
    0.1 < 1+x ∧ 1+x < 1.87 := by
  exact ⟨by linarith only [hl,hx], by nlinarith only [hr,hx']⟩

/-- Evaluation of B <= 210 K and B <= 41 I on one vector. The inputs
p,s,t,q represent P, the weights one and two, and the weight-one sum
for the support projector. -/
theorem support_comparison {p s t q n : ℝ}
    (hp : 0 ≤ p) (hs : 0 ≤ s) (ht : 0 ≤ t) (hn : 0 ≤ n)
    (hq : q ≤ 21*n) (hlo : q ≤ 10*(21*p + 3*s + 2*t))
    (hhi : 21*p + 3*s + 2*t ≤ 21*1.87*n) :
    t+q ≤ 210*(p+s+t) ∧ t+q ≤ 41*n := by
  exact ⟨by linarith only [hlo,hs,ht],by linarith only [hp,hs,hn,hq,hhi]⟩

/-- The parallelogram bound for the B form and the five-plane energy
bound on the second summand are external inputs. -/
theorem support_threshold {a b e bx bu bw : ℝ}
    (hne : 0 < a+b)
    (hQ : a ≤ 10*e) (hx : bx ≤ 210*e) (hu : bu ≤ 41*a)
    (hw : b ≤ 20000*bw) (htri : bw ≤ 2*(bx+bu)) :
    (a+b)/25000000 < e := by
  linarith only [hne,hQ,hx,hu,hw,htri]
end
end Q733.AxisInterval
