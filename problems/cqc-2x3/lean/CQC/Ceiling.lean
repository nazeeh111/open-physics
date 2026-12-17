import CQC.BiasSum
import CQC.Born

/-! Finite combinations in the universal bound and tests in the
obstruction. The analytic disk and integral certificates are external. -/

noncomputable section
namespace CQC.Ceiling
open Finset BiasSum Born
open scoped InnerProductSpace

def lam (d t : ℝ) := 1+d^2+2*d/3*(1+2/t)

theorem lam_pos {d t : ℝ} (hd : 0 ≤ d) (ht : 1 ≤ t) :
    0 < lam d t := by
  have hp : 0 < t := by linarith
  unfold lam
  positivity

/-- Paired quadratic cost after the angular comparison. -/
theorem cost_le {d t c v i : ℝ}
    (hd : 0 ≤ d) (had : d*(t-2/t) ≤ 1+d^2) (hi : 0 ≤ i)
    (ha : -2*c ≤ (1+2/t)*v+(t-2/t)*i) :
    (1+d^2)*(v-2/3*i)-4*d*c/3 ≤ lam d t*v := by
  have h1 := mul_le_mul_of_nonneg_left ha hd
  have h2 := mul_le_mul_of_nonneg_right had hi
  suffices h : 0 ≤ lam d t*v - ((1+d^2)*(v-2/3*i)-4*d*c/3) from sub_nonneg.mp h
  rw [show lam d t*v - ((1+d^2)*(v-2/3*i)-4*d*c/3) =
    (d*((1+2/t)*v+(t-2/t)*i)-d*(-2*c))* (2/3) +
      ((1+d^2)*i-d*(t-2/t)*i)*(2/3) by unfold lam; ring]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (by norm_num))
    (mul_nonneg (sub_nonneg.mpr h2) (by norm_num))

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem mix {g q r : ι → ℝ} {ex ez v w : ℝ} (hg : ∀ i, 0 ≤ g i)
    (h : ∀ i, q i + r i ≤ ex+ez) :
    ∑ i, g i*((q i-v)/2+(r i-w)/2) ≤ (∑ i, g i)*((ex-v)/2+(ez-w)/2) := by
  rw [sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by linarith only [h i]) (hg i)

/-- Use the actual spectral threshold theorem with scaled weights,
including the zero weight case. -/
theorem scaled {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Q R V : Basis3 E) (hm : ∀ i j, ‖⟪Q i,R j⟫_ℂ‖^2 = 1/3)
    (s : Fin 3 → ℝ) {h b e : ℝ} (he : 0 ≤ e) (hb : e ≤ b) (hh : b ≤ h)
    (ha : b^2 + 2*b*(h-e)/3 + (h-e)^2 ≤ h^2) :
    b*excess (diag Q V s)-e*excess (diag R V s) ≤ h*(excess s-excess (diag R V s)) := by
  have h0 := he.trans hb
  have h1 := sub_nonneg.mpr (hb.trans hh)
  rcases (h0.trans hh).eq_or_lt with hz|hz
  · have h2 : b = 0 := by linarith
    have h3 : e = 0 := by linarith
    simp [← hz,h2,h3]
  have h2 : (b/h)^2+2*(b/h)*((h-e)/h)/3+((h-e)/h)^2 ≤ 1 := by
    calc
      _ = (b^2 + 2*b*(h-e)/3 + (h-e)^2)/h^2 := by ring
      _ ≤ 1 := (div_le_one (pow_pos hz 2)).mpr ha
  have h3 := threshold Q R V hm s (div_nonneg h0 hz.le) (div_nonneg h1 hz.le) h2
  have h4 := mul_le_mul_of_nonneg_right h3 hz.le
  rw [add_mul,mul_right_comm (b/h),mul_right_comm ((h-e)/h),
      div_mul_cancel₀ _ hz.ne',div_mul_cancel₀ _ hz.ne'] at h4
  linarith only [h4]

theorem affine {x z p q w : ℝ} (T : Table ι x z) (f : ℝ → ℝ → ℝ)
    (h : ∀ u v, u^2+v^2 ≤ 1 → p*u+q*v-w ≤ f u v) :
    p*x+q*z-w-f x z ≤ T.gap f := by
  unfold Table.gap
  apply sub_le_sub_right
  calc
    _ = ∑ i, T.w i * (p*T.u i+q*T.v i-w) := by
      simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,
        mul_left_comm (T.w _) p,mul_left_comm (T.w _) q,← mul_sum,T.mass,T.first,T.second]
      ring
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _ _ (T.disk i)) (T.pos i)

/-- Two affine bounds and a strict test at the mean. -/
theorem upper {x z p q r s w y G₂ : ℝ}
    (Q : Table ι x z) (R : Table κ z x) (f g : ℝ → ℝ → ℝ)
    (ha : ∀ u v, u^2+v^2 ≤ 1 → p*u+q*v-w ≤ f u v)
    (hb : ∀ u v, u^2+v^2 ≤ 1 → r*u+s*v-y ≤ g u v)
    (hg : Q.gap f+R.gap g ≤ 2*(Real.log 2*G₂))
    (hc : f x z + g z x - (p+s)*x - (q+r)*z + w+y < 2*Real.log 2/300) :
    -G₂ < 1/300 := by
  apply lt_of_mul_lt_mul_left _ (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  linarith only [hg,hc,affine Q f ha,affine R g hb]

/-- A polynomial form of the supporting bound on the cost factor. -/
theorem lam_lower {d t : ℝ} (hd : 0 ≤ d) (ht : 1 ≤ t)
    (had : d*(t-2/t) ≤ 1+d^2) :
    (217*(1+d^2)+194*d)/219 ≤ lam d t := by
  have hp : 0 < t := by linarith
  have h : lam d t - (217*(1+d^2)+194*d)/219 =
        (2/219) * ((1+d^2-d*(t-2/t))+d*(t-12)^2/t) := by
    unfold lam
    field_simp
    ring
  apply sub_nonneg.mp
  rw [h]
  have h₀ := sub_nonneg.mpr had
  positivity

private theorem positive {a b c : ℝ}
    (ha : 0 < a) (hd : b^2 < 4*a*c) (d : ℝ) :
    0 < a*d^2+b*d+c := by
  apply pos_of_mul_pos_right _ ha.le
  linarith only [hd,sq_nonneg (2*a*d+b)]

def varU : ℝ := 156392024011/2102500000000
def covUV : ℝ := -232321960489/2102500000000
def varV : ℝ := 461352500511/2102500000000

def average (f : ℝ → ℝ → ℝ) : ℝ :=
  (84569/145000)*f (64/100) (6/100)+(29273/72500)*f (9/100) (96/100)+
  (13/1000)*f 0 (-1)

def mean : ℝ := 593933/1450000

theorem data :
    average (fun _ _ => 1) = 1 ∧
    average (fun u _ => u) = mean ∧ average (fun _ v => v) = mean ∧
    average (fun u _ => (u-mean)^2) = varU ∧
    average (fun u v => (u-mean)*(v-mean)) = covUV ∧
    average (fun _ v => (v-mean)^2) = varV := by
  norm_num [average,mean,varU,varV,covUV]

theorem profit {d t : ℝ} (hd : 0 ≤ d) (ht : 1 ≤ t)
    (had : d*(t-2/t) ≤ 1+d^2) :
    ((varV-2*covUV*d+varU*d^2)/lam d t-varV)/2 < 151/100000 := by
  let k := varV+302/100000
  have hk : 0 < k := by norm_num [k,varV]
  have p := positive (a := k*217/219-varU) (b := k*194/219+2*covUV)
    (c := k*217/219-varV) (by norm_num [k,varU,varV])
    (by norm_num [k,varU,varV,covUV]) d
  have h : (varV-2*covUV*d+varU*d^2)/lam d t < k := by
    rw [div_lt_iff₀ (lam_pos hd ht)]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (lam_lower hd ht had) hk.le)
    apply sub_pos.mp
    convert p using 1
    ring
  dsimp [k] at h
  linarith only [h]

def phi (q r : ℝ) :=
  if 3*q ≤ r then 0 else if 3*r ≤ q then q-r else
  Real.sqrt ((9*q^2-6*q*r+9*r^2)/8)-r

theorem ellipse {b a q r : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hp : b^2+2*b*a/3+a^2 ≤ 1) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    b*q+a*r-r ≤ phi q r := by
  unfold phi
  split_ifs with h k
  · have l : a+b/3 ≤ 1 := by nlinarith only [hp,sq_nonneg b]
    linarith only [mul_le_mul_of_nonneg_right l hr,mul_le_mul_of_nonneg_left h hb]
  · have l : b+a/3 ≤ 1 := by nlinarith only [hp,sq_nonneg a]
    linarith only [mul_le_mul_of_nonneg_right l hq,mul_le_mul_of_nonneg_left k ha]
  have h0 : 0 ≤ 9*q^2-6*q*r+9*r^2 := by
    linarith only [sq_nonneg (q-r),sq_nonneg q,sq_nonneg r]
  have h1 : (b*q+a*r)^2 ≤ (9*q^2-6*q*r+9*r^2)/8 := by
    linarith only [mul_le_mul_of_nonneg_right hp h0,
      sq_nonneg ((q-3*r)*b+(3*q-r)*a)]
  exact sub_le_sub_right (Real.le_sqrt_of_sq_le h1) r

theorem obstruction {raw f h k μ K : ℝ} (hm' : μ ≤ 1)
    (hraw : raw < -398/100000) (hf : f < 151/100000) (hh : h < 246/1000000)
    (hk : k ≤ μ*(151/100000)) (hu : K ≤ raw+k+(1-μ)*f+h)
    (hlog : Real.log 2 < 694/1000) :
    K < -(2/625)*Real.log 2 := by
  have hv := mul_le_mul_of_nonneg_left hf.le (sub_nonneg.mpr hm')
  linarith only [hraw,hh,hk,hu,hlog,hv]

/-- A second incompatibility proof, directly from the two-ray bound. -/
theorem impossible {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Q R V : Basis3 E)
    (hm : ∀ i j, ‖⟪Q i,R j⟫_ℂ‖^2 = 1/3)
    (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i=1)
    (hp : diag Q V w 0 = (84569/145000)*(94/100)/(1-593933/1450000))
    (hr : diag R V w 2 = (13/1000)/(1-593933/1450000)) :
    False := by
  have h : (3/5)*diag Q V w 0-(3/5)*diag R V w 2 ≤ (1:ℝ)/2 := by
    rw [show (1:ℝ)/2 = (∑ i, w i)*(1/2) by rw [hs,one_mul]]
    unfold Born.diag
    simp only [mul_sum,sum_mul,← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    have h1 := (rays (a := 3/5) (b := 3/5) (by norm_num) (by norm_num) (by norm_num)
      (Q.orthonormal.1 0) (R.orthonormal.1 2) (V.orthonormal.1 i) (hm 0 2)).2
    unfold prob
    linarith only [mul_le_mul_of_nonneg_left h1 (hw i)]
  rw [hp,hr] at h
  norm_num at h

end CQC.Ceiling
