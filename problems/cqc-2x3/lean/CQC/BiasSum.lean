import CQC.Paired

/-! Residual threshold weights and the implication from two supporting
planes to the information gap. Analytic entropy and supporting plane
inputs are stated as hypotheses. -/

noncomputable section
namespace CQC.BiasSum
open Finset Paired

def b (t : ℝ) := (1-t^2)*(9/25-21/100*t^2)
def e (t : ℝ) := b t/3+23/50*(b t)^2

theorem weights {t : ℝ} (ht : t^2 ≤ 1) :
    0 ≤ b t ∧ 0 ≤ 1-e t ∧ (b t)^2+2*b t*(1-e t)/3+(1-e t)^2 ≤ 1 := by
  have h₁ : 0 ≤ b t := mul_nonneg (sub_nonneg.mpr ht) (by linarith)
  have h₂ : b t ≤ 9/25 := by
    unfold b
    nlinarith only [ht,sq_nonneg t,mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht)]
  have h₃ := pow_le_pow_left₀ h₁ h₂ 2
  refine ⟨h₁,?_,?_⟩
  · unfold e
    linarith only [h₂,h₃]
  · unfold e
    have h₄ : 0 ≤ 23/25-8/9-(23/50)^2*(b t)^2 := by linarith only [h₃]
    linarith only [mul_nonneg (sq_nonneg (b t)) h₄]

def pp (t : ℝ) := 9/25*t^2-21/100*t^4
def ll (t : ℝ) :=
  (179616*t^2-199168*t^4+89838*t^6-20286*t^8)/1000000

theorem polynomials (t : ℝ) :
    (1-t^2)*pp t=t^2*b t ∧ (1-t^2)*ll t=t^2*e t := by
  constructor <;> simp only [pp,ll,e,b] <;> ring

theorem residual {t q r c : ℝ} (ht : t^2 < 1)
    (h : ∀ a f : ℝ, 0 ≤ a → 0 ≤ f → a^2+2*a*f/3+f^2 ≤ 1 →
      a*q+f*r ≤ c) :
    pp t*q-ll t*r ≤ (1/(1-t^2)-1)*(c-r) := by
  obtain ⟨hc,hd,he⟩ := weights ht.le
  have hh := mul_le_mul_of_nonneg_left (h _ _ hc hd he) (sq_nonneg t)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht)
  have hh' := (polynomials t)
  rw [← mul_assoc (1-t^2) _ (c-r),mul_sub (1-t^2) (1/(1-t^2)),
    mul_one_div_cancel (sub_ne_zero.mpr ht.ne')]
  linarith only [hh,congrArg (fun x => x*q) hh'.1,congrArg (fun x => x*r) hh'.2]

def j (F P L : ℝ → ℝ) (u v : ℝ) :=
  F (u^2+v^2)-F (u^2)-F (v^2)+P u-L v+
  ((v-d*u)^2/cost-v^2)/2-(u^2+v^2)/1000

def Plane (f : ℝ → ℝ → ℝ) (x z : ℝ) : Prop :=
  ∃ a c : ℝ, ∀ u v : ℝ, u^2+v^2 ≤ 1 →
    f x z + a*(u-x)+c*(v-z) ≤ f u v

structure Table (ι : Type*) [Fintype ι] (x z : ℝ) where
  w : ι → ℝ
  u : ι → ℝ
  v : ι → ℝ
  pos : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 1
  first : ∑ i, w i*u i = x
  second : ∑ i, w i*v i = z
  disk : ∀ i, (u i)^2+(v i)^2 ≤ 1

namespace Table
variable {ι : Type*} [Fintype ι] {x z : ℝ} (Q : Table ι x z)

def gap (f : ℝ → ℝ → ℝ) :=
  ∑ i, Q.w i*f (Q.u i) (Q.v i) - f x z

def var (a c : ℝ) :=
  ∑ i, Q.w i*(a*(Q.u i-x)+c*(Q.v i-z))^2

def totalVar := Q.var 1 0+Q.var 0 1

theorem plane_gap {f : ℝ → ℝ → ℝ} (h : Plane f x z) : 0 ≤ Q.gap f := by
  obtain ⟨a,c,h⟩ := h
  apply sub_nonneg.mpr
  calc
    _ = ∑ i, Q.w i*(f x z+(Q.u i-x)*a+(Q.v i-z)*c) := by
      simp only [mul_add,← mul_assoc,mul_sub,sum_add_distrib,sum_sub_distrib,
        ← sum_mul,Q.mass,Q.first,Q.second]
      ring
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (by rw [mul_comm _ a,mul_comm _ c]; exact h _ _ (Q.disk i)) (Q.pos i)

theorem square (a c : ℝ) :
    Q.gap (fun u v => (a*u+c*v)^2) = Q.var a c := by
  unfold gap var
  have h : ∀ i, Q.w i*(a*(Q.u i-x)+c*(Q.v i-z))^2 =
      Q.w i*(a*Q.u i+c*Q.v i)^2 - Q.w i*Q.u i*(2*a*(a*x+c*z)) -
      Q.w i*Q.v i*(2*c*(a*x+c*z)) + Q.w i*(a*x+c*z)^2 := by intro i; ring
  simp_rw [h]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← sum_mul,← sum_mul,
    ← sum_mul,Q.mass,Q.first,Q.second]
  ring

theorem identity (F P L : ℝ → ℝ) :
    Q.gap (j F P L) =
    Q.gap (fun u v => F (u^2+v^2)-F (u^2)-F (v^2)) +
    Q.gap (fun u _ => P u) - Q.gap (fun _ v => L v) +
    (Q.var (-d) 1/cost-Q.var 0 1)/2-Q.totalVar/1000 := by
  unfold totalVar
  rw [← Q.square (-d) 1,← Q.square 0 1,← Q.square 1 0]
  simp only [gap,j,zero_mul,one_mul,add_zero,zero_add,neg_mul,neg_add_eq_sub,
    mul_add,mul_sub,← mul_div_assoc,sum_add_distrib,sum_sub_distrib,← sum_div]
  ring

end Table

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {x z : ℝ}

theorem paired_gap (Q : Table ι x z) (R : Table κ z x)
    (F P L : ℝ → ℝ) {G lx lz ex ez : ℝ}
    (hq : Q.gap (fun u v => F (u^2+v^2)-F (u^2)-F (v^2))+lx ≤ G)
    (hr : R.gap (fun u v => F (u^2+v^2)-F (u^2)-F (v^2))+lz ≤ G)
    (hx : (ex-R.var 0 1)/2+Q.gap (fun u _ => P u)-R.gap (fun _ v => L v) ≤ lx)
    (hz : (ez-Q.var 0 1)/2+R.gap (fun u _ => P u)-Q.gap (fun _ v => L v) ≤ lz)
    (he : Q.var (-d) 1/cost+R.var (-d) 1/cost ≤ ez+ex) :
    Q.gap (j F P L)+R.gap (j F P L)+(Q.totalVar+R.totalVar)/1000 ≤ 2*G := by
  rw [Q.identity,R.identity]
  linarith only [hq,hr,hx,hz,he]

theorem bits (Q : Table ι x z) (R : Table κ z x)
    (F P L : ℝ → ℝ) {G₂ : ℝ}
    (hq : Plane (j F P L) x z) (hr : Plane (j F P L) z x)
    (hg : Q.gap (j F P L)+R.gap (j F P L)+(Q.totalVar+R.totalVar)/1000 ≤
      2*(Real.log 2*G₂)) :
    (Q.totalVar+R.totalVar)/(2000*Real.log 2) ≤ G₂ := by
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  rw [div_le_iff₀ (by positivity : 0 < 2000*Real.log 2)]
  linarith only [Q.plane_gap hq,R.plane_gap hr,hg]


/-- Binary relative entropy in nats. A zero-mass term vanishes. -/
def binaryD (u x : ℝ) :=
  ((1+u)*Real.log ((1+u)/(1+x)) + (1-u)*Real.log ((1-u)/(1-x)))/2

private theorem ratio {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    p*Real.log (p/q) ≤ p*(p/q-1) := by
  rcases hp.eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos h hq)) hp

theorem binary_bound {u x : ℝ} (hu : u^2 ≤ 1) (hx : x^2 < 1) :
    binaryD u x ≤ (u-x)^2/(1-x^2) := by
  have ha : 0 < 1+x := by nlinarith [sq_nonneg (x+1)]
  have hb : 0 < 1-x := by nlinarith [sq_nonneg (x-1)]
  have hc : 0 < 1-x^2 := sub_pos.mpr hx
  have hp := ratio (show 0 ≤ 1+u by nlinarith [sq_nonneg (u+1)]) ha
  have hq := ratio (show 0 ≤ 1-u by nlinarith [sq_nonneg (u-1)]) hb
  refine (div_le_div_of_nonneg_right (add_le_add hp hq) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  field_simp
  ring

theorem coordinates {x z : ℝ} (hs : 6/5 ≤ x+z) (hd : x^2+z^2 ≤ 1) :
    81/1600 ≤ 1-z^2 := by
  have h : 9/40 ≤ x := by
    by_contra! h0
    have h1 : 0 ≤ (z-(6/5-x))*(z+(6/5-x)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith only [h0,h1,hd,sq_nonneg (x-9/40)]
  linarith only [hd,pow_le_pow_left₀ (by norm_num) h 2]

def measured (Q : Table ι x z) := ∑ i, Q.w i*binaryD (Q.v i) z

theorem information_le (Q : Table ι x z) (hs : 6/5 ≤ x+z) (hd : x^2+z^2 ≤ 1) :
    measured Q ≤ 1600/81*Q.totalVar := by
  have hz := coordinates hs hd
  have hn : 0 ≤ Q.var 1 0 := sum_nonneg fun i _ => mul_nonneg (Q.pos i) (sq_nonneg _)
  have hv : measured Q ≤ 1600/81*Q.var 0 1 := by
    unfold measured Table.var
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hf := Q.disk i
    have hi := binary_bound (show (Q.v i)^2 ≤ 1 by linarith [sq_nonneg (Q.u i)])
      (show z^2 < 1 by linarith)
    have hh := hi.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hz)
    simp only [zero_mul,zero_add,one_mul]
    linarith only [mul_le_mul_of_nonneg_left hh (Q.pos i)]
  unfold Table.totalVar
  linarith only [hv,hn]

/-- Relative form. Both the total and the measured informations use nats. -/
theorem relative (Q : Table ι x z) (R : Table κ z x)
    (hs : 6/5 ≤ x+z) (hd : x^2+z^2 ≤ 1) (I : ℝ)
    (hg : (Q.totalVar+R.totalVar)/2000 ≤ I-measured Q-measured R) :
    I/40000 ≤ I-measured Q-measured R := by
  have hh := information_le Q hs hd
  have hj := information_le R (by linarith) (by linarith)
  have hq : 0 ≤ Q.totalVar := by
    exact add_nonneg (sum_nonneg fun i _ => mul_nonneg (Q.pos i) (sq_nonneg _))
      (sum_nonneg fun i _ => mul_nonneg (Q.pos i) (sq_nonneg _))
  have hr : 0 ≤ R.totalVar := by
    exact add_nonneg (sum_nonneg fun i _ => mul_nonneg (R.pos i) (sq_nonneg _))
      (sum_nonneg fun i _ => mul_nonneg (R.pos i) (sq_nonneg _))
  linarith only [hh,hj,hg,hq,hr]

end CQC.BiasSum
