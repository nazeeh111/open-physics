import PQSP.Ratio

/-!
A certificate from two points of an interval. Only evaluations at those
points enter the lower bound. No condition about the maxima of all possible
subproducts is used. The witness supplies its own continuous upper bound.

The list consists of occurrences, so repeated factors are permitted.
The values are squared moduli. The score is an arbitrary odd integer.
-/

noncomputable section
namespace PQSP.Probes

structure Pair where
  left : ℝ
  right : ℝ
  left_in : |left| ≤ 1
  right_in : |right| ≤ 1

structure Column (p : Pair) where
  eval : ℝ → ℝ
  nn : ∀ x, 0 ≤ eval x
  at_left : 0 < eval p.left
  at_right : 0 < eval p.right
  index : ℤ

variable {p : Pair}

/-- The quadratic factor of a root with projection a and squared height h. -/
def quadratic (p : Pair) (a h : ℝ) (j : ℤ) (hn : 0 ≤ h)
    (hl : 0 < (p.left-a)^2+h) (hr : 0 < (p.right-a)^2+h) : Column p where
  eval x := (x-a)^2+h
  nn _ := add_nonneg (sq_nonneg _) hn
  at_left := hl
  at_right := hr
  index := j

def weight (z : Column p) : ℤ := 2*z.index + 1

def value (l : List (Column p)) (x : ℝ) : ℝ :=
  (l.map fun z => z.eval x).prod

def score (l : List (Column p)) : ℤ := (l.map weight).sum

def ratio (l : List (Column p)) : ℝ := value l p.right / value l p.left

def drift (b : ℝ) (d : ℕ) (z : Column p) : ℝ :=
  min 1 ((z.eval p.right / z.eval p.left)^d / b ^ (weight z))

def retain (b : ℝ) (d : ℕ) (l : List (Column p)) : ℝ :=
  (l.map (drift b d)).prod

inductive Deal : List (Column p) → List (Column p) → List (Column p) → Prop where
  | empty : Deal [] [] []
  | left (z : Column p) {l u v} : Deal l u v → Deal (z::l) (z::u) v
  | right (z : Column p) {l u v} : Deal l u v → Deal (z::l) u (z::v)

theorem value_nn (l : List (Column p)) (x : ℝ) : 0 ≤ value l x := by
  induction l with
  | nil => simp [value]
  | cons z l ih => exact mul_nonneg (z.nn x) ih

theorem ends (l : List (Column p)) :
    0 < value l p.left ∧ 0 < value l p.right := by
  induction l with
  | nil => simp [value]
  | cons z l ih => exact ⟨mul_pos z.at_left ih.1, mul_pos z.at_right ih.2⟩

theorem ratio_positive (l : List (Column p)) : 0 < ratio l :=
  div_pos (ends l).2 (ends l).1

theorem product_identity {l u v : List (Column p)} (h : Deal l u v) (x : ℝ) :
    value l x = value u x * value v x := by
  induction h with
  | empty => simp [value]
  | left z _ ih => simp only [value, List.map_cons, List.prod_cons] at *; rw [ih, mul_assoc]
  | right z _ ih =>
    simp only [value, List.map_cons, List.prod_cons] at *
    rw [ih, mul_left_comm]

theorem score_add {l u v : List (Column p)} (h : Deal l u v) :
    score l = score u + score v := by
  induction h with
  | empty => simp [score]
  | left z _ ih => simp only [score, List.map_cons, List.sum_cons] at *; omega
  | right z _ ih => simp only [score, List.map_cons, List.sum_cons] at *; omega

theorem score_parity (l : List (Column p)) :
    ∃ m : ℤ, score l = 2*m + l.length := by
  induction l with
  | nil => exact ⟨0,by norm_num [score]⟩
  | cons z l ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨z.index + m, ?_⟩
    change weight z + score l = _
    rw [List.length_cons,hm,weight]
    omega

theorem signed_alternative {l u v : List (Column p)} (h : Deal l u v)
    (hz : score l = 0) (ho : u.length % 2 = 1) :
    1 ≤ score u ∨ 1 ≤ score v := by
  have hadd := score_add h
  obtain ⟨m,hm⟩ := score_parity u
  omega

variable {b : ℝ}

theorem drift_range (hb : 1 ≤ b) (d : ℕ) (z : Column p) :
    0 < drift b d z ∧ drift b d z ≤ 1 := by
  have hb' : 0 < b := by linarith
  exact ⟨lt_min zero_lt_one
      (div_pos (pow_pos (div_pos z.at_right z.at_left) d) (zpow_pos hb' _)),
    min_le_left _ _⟩

theorem retain_range (hb : 1 ≤ b) (d : ℕ) (l : List (Column p)) :
    0 < retain b d l ∧ retain b d l ≤ 1 := by
  induction l with
  | nil => simp [retain]
  | cons z l ih =>
    obtain ⟨h₁,h₂⟩ := drift_range hb d z
    exact ⟨mul_pos h₁ ih.1, (mul_le_mul h₂ ih.2 ih.1.le zero_le_one).trans_eq (one_mul _)⟩

theorem retain_split (b : ℝ) (d : ℕ) {l u v : List (Column p)} (h : Deal l u v) :
    retain b d l = retain b d u * retain b d v := by
  induction h with
  | empty => simp [retain]
  | left z _ ih => simp only [retain, List.map_cons, List.prod_cons] at *; rw [ih,mul_assoc]
  | right z _ ih => simp only [retain, List.map_cons, List.prod_cons] at *; rw [ih,mul_left_comm]

theorem power_bound (hb : 1 ≤ b) (d : ℕ) (l : List (Column p)) :
    b ^ (score l) * retain b d l ≤ (ratio l)^d := by
  have hb' : 0 < b := by linarith
  induction l with
  | nil => simp [retain,score,ratio,value]
  | cons z l ih =>
    have hstep : b ^ (weight z) * drift b d z ≤ (z.eval p.right / z.eval p.left)^d := by
      rw [mul_comm, ← le_div_iff₀ (zpow_pos hb' _)]
      exact min_le_right _ _
    change b ^ (weight z + score l) * (drift b d z * retain b d l) ≤
      ((z.eval p.right * value l p.right) / (z.eval p.left * value l p.left))^d
    rw [zpow_add₀ hb'.ne', mul_mul_mul_comm, mul_div_mul_comm, mul_pow]
    exact mul_le_mul hstep ih
      (mul_pos (zpow_pos hb' _) (retain_range hb d l).1).le
      (pow_pos (div_pos z.at_right z.at_left) d).le

theorem assigned_bound (hb : 1 ≤ b) (d : ℕ) {l u v : List (Column p)}
    (h : Deal l u v) (hu : 1 ≤ score u) :
    b * retain b d l ≤ (ratio u)^d := by
  have e := zpow_le_zpow_right₀ hb hu
  rw [zpow_one] at e
  rw [retain_split b d h]
  exact le_trans (mul_le_mul e
    (mul_le_of_le_one_right (retain_range hb d u).1.le (retain_range hb d v).2)
    (mul_pos (retain_range hb d u).1 (retain_range hb d v).1).le
    (zpow_pos (by linarith : 0 < b) _).le) (power_bound hb d _)

theorem swap {l u v : List (Column p)} (h : Deal l u v) : Deal l v u := by
  induction h with
  | empty => exact .empty
  | left z _ ih => exact .right z ih
  | right z _ ih => exact .left z ih

theorem cross {l u v : List (Column p)} (h : Deal l u v) :
    value u p.right * value v p.left = ratio u * value l p.left := by
  unfold ratio
  rw [product_identity h, ← mul_assoc, div_mul_cancel₀ _ (ends u).1.ne']

/-- One of the two orders of the probes works on every allowed row. -/
theorem bound (hb : 1 ≤ b) {d : ℕ} (hd : d ≠ 0) {l u v : List (Column p)}
    (h : Deal l u v) (hz : score l = 0) (ho : u.length % 2 = 1)
    {r : ℝ} (hr : r^d ≤ b * retain b d l) :
    ∃ x y : ℝ, |x| ≤ 1 ∧ |y| ≤ 1 ∧
           r * value l p.left ≤ value u x * value v y := by
  rcases signed_alternative h hz ho with hu|hv
  · refine ⟨p.right,p.left,p.right_in,p.left_in,?_⟩
    rw [cross h]
    exact mul_le_mul_of_nonneg_right
      (le_of_pow_le_pow_left₀ hd (ratio_positive _).le
        (hr.trans (assigned_bound hb d h hu))) (ends l).1.le
  · refine ⟨p.left,p.right,p.left_in,p.right_in,?_⟩
    rw [mul_comm (value u p.left), cross (swap h)]
    exact mul_le_mul_of_nonneg_right
      (le_of_pow_le_pow_left₀ hd (ratio_positive _).le
        (hr.trans (assigned_bound hb d (swap h) hv))) (ends l).1.le

/-- The two independent maxima can be certified by comparing all pairs.
The last line states optimality against arbitrary competitors of the same sizes. -/
theorem optimum (hb : 1 ≤ b) {d : ℕ} (hd : d ≠ 0) {l u v : List (Column p)}
    (h : Deal l u v) (hz : score l = 0) (ho : u.length % 2 = 1)
    (hm : u.length = v.length) (hp : ∀ x : ℝ, |x| ≤ 1 → value u x ≤ value u p.right)
    (hn : ∀ y : ℝ, |y| ≤ 1 → value v y ≤ value v p.left)
    (ht : (ratio u)^d ≤ b * retain b d l) :
    u.length = v.length ∧ (∀ x, value l x = value u x * value v x) ∧
    ∀ a c, Deal l a c → a.length = u.length →
    ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧
      ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
          value u x * value v y ≤ value a s * value c t := by
  refine ⟨hm, product_identity h, ?_⟩
  intro a c hac ha
  obtain ⟨s,t,hs,ht',he⟩ := bound hb hd hac hz (ha.symm ▸ ho) ht
  refine ⟨s,t,hs,ht',?_⟩
  intro x y hx hy
  apply le_trans (mul_le_mul (hp x hx) (hn y hy) (value_nn v y) (ends u).2.le)
  rwa [cross h]

/-- Ratio of one inner quadratic to its value at the positive probe,
times a share of the four exterior squared factors. -/
def gate (c t : ℝ) : ℝ := (t+c*(t-1)^2)*((9-t^2)/8)^4

def cap : ℝ := 4096/6561

theorem gate_identity (u t : ℝ) (hu : -1 < u) :
    (1+t^2+2*u*t)/(2*(1+u))*((9-t^2)/8)^4 = gate (1/(2*(1+u))) t := by
  have hp : 0 < 1+u := by linarith
  unfold gate
  apply congrArg (fun x : ℝ => x * ((9-t^2)/8)^4)
  field_simp
  ring

theorem gate_envelope {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 2) : gate cap t ≤ 1 := by
  have hs : t^2 ≤ 4 := by nlinarith
  have h : 0 ≤ (10700991 - 2512863*t^2) + t*(6472062 - 1544508*t^2) +
                 t^4*(216513-6561*t^2) + t^5*(134334-4096*t^2) := by
    have a : 0 ≤ 10700991 - 2512863*t^2 := by linarith
    have b : 0 ≤ 6472062 - 1544508*t^2 := by linarith
    have c : 0 ≤ 216513-6561*t^2 := by linarith
    have d : 0 ≤ 134334-4096*t^2 := by linarith
    exact add_nonneg (add_nonneg (add_nonneg a (mul_nonneg ht b))
       (mul_nonneg (by positivity) c)) (mul_nonneg (by positivity) d)
  have e : 1-gate cap t =
      (t*(t-1)^2)*((10700991 - 2512863*t^2) + t*(6472062 - 1544508*t^2) +
             t^4*(216513-6561*t^2) + t^5*(134334-4096*t^2))/(4096*6561) := by
    unfold gate cap
    ring
  exact sub_nonneg.mp (e.symm ▸ div_nonneg (mul_nonneg (by positivity) h) (by norm_num))

theorem gate_pos {t c : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 2) (hc : 0 < c) :
    0 < gate c t := by
  have e : 0 < (9-t^2)/8 := by nlinarith
  apply mul_pos _ (pow_pos e _)
  rcases ht.eq_or_lt with he|he
  · rw [← he]; simpa using hc
  · exact add_pos_of_pos_of_nonneg he (mul_nonneg hc.le (sq_nonneg _))

theorem gate_log {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 2)
    (cs : List ℝ) (hc : ∀ c ∈ cs, 0 < c) :
    0 < (cs.map fun c => gate c t).prod ∧
    Real.log (cs.map fun c => gate c t).prod ≤
       (cs.sum - cs.length * cap) * ((t-1)^2 * ((9-t^2)/8)^4) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨a,b⟩ := ih (fun d hd => hc d (List.mem_cons_of_mem _ hd))
    have g := gate_pos ht ht' (hc c (by simp))
    simp only [List.map_cons,List.prod_cons,List.length_cons,List.sum_cons]
    refine ⟨mul_pos g a, ?_⟩
    rw [Real.log_mul g.ne' a.ne']
    have h : Real.log (gate c t) ≤ (c-cap) * ((t-1)^2 * ((9-t^2)/8)^4) := by
      have hh := sub_le_sub_left (gate_envelope ht ht') (gate c t)
      refine (Real.log_le_sub_one_of_pos g).trans (hh.trans_eq ?_)
      unfold gate
      ring
    push_cast
    exact (add_le_add h b).trans_eq (by ring)

/-- This is a continuous certificate for any list of the normalized packets,
even when a single packet exceeds one on its own. -/
theorem half_window (cs : List ℝ) (hc : ∀ c ∈ cs, 0 < c)
    (hm : cs.sum ≤ cs.length * cap) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 2) :
    (cs.map fun c => gate c t).prod ≤ 1 := by
  obtain ⟨hp,hlog⟩ := gate_log ht ht' cs hc
  apply (Real.log_le_log_iff hp zero_lt_one).mp
  rw [Real.log_one]
  exact hlog.trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm) (by positivity))

section Price

/-- The two alternatives for the odd and even lists of the half-line
problem. The proof chooses a single alternative for both upper bounds. -/
theorem paired_prices {H J K : ℝ} (hh : 0 < H) (hk : 0 < K) (hjk : K ≤ J) :
    min (K/(H*J)) (H/(J*K)) ≤ 1 / max H J := by
  have hj := hk.trans_le hjk
  rcases le_total J H with h|h
  · rw [max_eq_left h]
    exact (min_le_left _ _).trans (by rw [div_le_div_iff₀ (by positivity) hh]; nlinarith)
  · rw [max_eq_right h]
    rcases le_total H K with e|e
    · exact (min_le_right _ _).trans (by rw [div_le_div_iff₀ (by positivity) hj]; nlinarith)
    · exact (min_le_left _ _).trans (by rw [div_le_div_iff₀ (by positivity) hj]; nlinarith)

/-- Combining two valid lower estimates for the loss on a link. -/
theorem link_loss {b a x y : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b * min x y ≤ (b-a)*x+a*y := by
  have h := mul_le_mul_of_nonneg_left (min_le_left x y) (sub_nonneg.mpr hab)
  have k := mul_le_mul_of_nonneg_left (min_le_right x y) ha
  linarith

/-- A signed real zero count tightens the winding capacity. -/
theorem half_capacity {n e z w : ℤ} (h : w-e ≤ n-z) :
    (z+w)/2 ≤ (n+e)/2 := by omega

/-- Lower bound on the total absolute coefficient weight of a signed
expansion. The entries are (coefficient, value at the probe). When each
term takes value one at the endpoint, the second sum is the endpoint value. -/
theorem word_price (l : List (ℝ × ℝ)) (h : ∀ u ∈ l, 0 ≤ u.2 ∧ u.2 ≤ 1) :
    2*(l.map fun u => u.1*u.2).sum - (l.map Prod.fst).sum ≤
      (l.map fun u => |u.1|).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h₁ := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    obtain ⟨h₂,h₃⟩ := h a (by simp)
    simp only [List.map_cons,List.sum_cons]
    rcases le_total a.1 0 with e|e
    · rw [abs_of_nonpos e]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg e h₂]
    · rw [abs_of_nonneg e]
      nlinarith [mul_le_of_le_one_right e h₃]

end Price
end PQSP.Probes


/-!
A table can be given by its finite entries. The verification conditions
only require that each old entry has skip and inclusion offers at least
as large as a stored new price. An absent entry has no obligations.

This version uses the equal odd-cardinality orientation, with arbitrary
positive integer modulus, base and a price per label of one.
-/
namespace PQSP.Probes

variable {p : Pair}

/-- Prices stored at reachable remainders. -/
inductive Offers (b : ℝ) (d : ℤ) :
    List (Column p) → (ℤ → ℝ → Prop) → Prop where
  | start {X} (h : X 0 1) : Offers b d [] X
  | step (z : Column p) {l X Y} (before : Offers b d l X)
      (keep : ∀ v a, X v a → ∃ c, Y v c ∧ c ≤ a)
      (take : ∀ v a, X v a →
        ∃ c, Y ((v + weight z) % d) c ∧ c * b ^ ((v + weight z) / d) ≤
          a * (z.eval p.right / z.eval p.left)) :
      Offers b d (z::l) Y

variable {d : ℤ} {b : ℝ} {l u v : List (Column p)} {X : ℤ → ℝ → Prop}

theorem reach (hb : 0 < b) (hd : 0 < d)
    (hX : Offers b d l X) (h : Deal l u v) :
    ∃ r j a, 0 ≤ r ∧ r < d ∧ score u = r + j*d ∧ X r a ∧
      a * b ^ j ≤ ratio u := by
  induction hX generalizing u v with
  | start h0 =>
    cases h
    exact ⟨0,0,1,le_rfl,hd,by simp [score],h0,by simp [ratio,value]⟩
  | step z _ keep take ih =>
    cases h with
    | right _ he =>
      obtain ⟨r,j,a,hr,hr',hs,hval,ha⟩ := ih he
      obtain ⟨c,hc,hca⟩ := keep r a hval
      exact ⟨r,j,c,hr,hr',hs,hc,
        (mul_le_mul_of_nonneg_right hca (zpow_pos hb j).le).trans ha⟩
    | left _ he =>
      obtain ⟨r,j,a,hr,hr',hs,hval,ha⟩ := ih he
      obtain ⟨c,hc,hca⟩ := take r a hval
      refine ⟨(r+weight z)%d,(r+weight z)/d+j,c, Int.emod_nonneg _ hd.ne',
        Int.emod_lt_of_pos _ hd,?_,hc,?_⟩
      · simp only [score,List.map_cons,List.sum_cons] at hs ⊢
        have hx := Int.emod_add_ediv (r+weight z) d
        rw [hs, add_mul, mul_comm ((r+weight z)/d)]
        omega
      · have hs' := (div_pos z.at_right z.at_left).le
        rw [zpow_add₀ hb.ne', ← mul_assoc]
        apply (mul_le_mul_of_nonneg_right hca (zpow_pos hb j).le).trans
        rw [mul_right_comm]
        apply (mul_le_mul_of_nonneg_right ha hs').trans
        simp only [ratio,value,List.map_cons,List.prod_cons]
        rw [← div_mul_div_comm, mul_comm]

/-- Test the lowest allowed lift at each remainder and use monotonicity. -/
def FloorOK (X : ℤ → ℝ → Prop) (b L : ℝ) (d : ℤ) : Prop :=
  ∀ r a, X r a → 0 ≤ r → r < d →
    0 ≤ a ∧ L ≤ a * b ^ (if r = 0 then (1:ℤ) else 0)

theorem lift_offer (hb : 1 ≤ b) (hd : 0 < d)
    (hX : Offers b d l X) {L : ℝ} (hL : FloorOK X b L d)
    (h : Deal l u v) (hs : 1 ≤ score u) : L ≤ ratio u := by
  have h0 : 0 < b := by linarith
  obtain ⟨r,j,a,hr,hr',he,ha,hu⟩ := reach h0 hd hX h
  obtain ⟨hap,hLe⟩ := hL r a ha hr hr'
  have hj : (if r = 0 then (1:ℤ) else 0) ≤ j := by
    by_cases h' : r = 0
    · rw [if_pos h']
      by_contra! hlt
      have hnn := mul_nonpos_of_nonpos_of_nonneg (show j ≤ 0 by omega) hd.le
      omega
    · rw [if_neg h']
      by_contra! hlt
      have hnn := mul_le_mul_of_nonneg_right (show j ≤ -1 by omega) hd.le
      omega
  exact hLe.trans ((mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hb hj) hap).trans hu)

/-- The remainder certificate covers all oriented competitors. -/
theorem remainder_optimum (hb : 1 ≤ b) (hd : 0 < d)
    (hX : Offers b d l X) (h : Deal l u v) (hz : score l = 0)
    (ho : u.length % 2 = 1) (hm : u.length = v.length)
    (hp : ∀ x : ℝ, |x| ≤ 1 → value u x ≤ value u p.right)
    (hn : ∀ y : ℝ, |y| ≤ 1 → value v y ≤ value v p.left)
    (hL : FloorOK X b (ratio u) d) :
    u.length = v.length ∧ (∀ x, value l x = value u x * value v x) ∧
    ∀ a c, Deal l a c → a.length = u.length →
    ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧
      ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
          value u x * value v y ≤ value a s * value c t := by
  refine ⟨hm, product_identity h, ?_⟩
  intro a c hac ha
  have aux : ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
      value u x * value v y ≤ ratio u * value l p.left := by
    intro x y hx hy
    rw [← cross h]
    exact mul_le_mul (hp x hx) (hn y hy) (value_nn v y) (ends u).2.le
  rcases signed_alternative hac hz (ha.symm ▸ ho) with h₁|h₂
  · refine ⟨p.right,p.left,p.right_in,p.left_in,?_⟩
    intro x y hx hy
    rw [cross hac]
    exact (aux x y hx hy).trans (mul_le_mul_of_nonneg_right
      (lift_offer hb hd hX hL hac h₁) (ends l).1.le)
  · refine ⟨p.left,p.right,p.left_in,p.right_in,?_⟩
    intro x y hx hy
    rw [mul_comm (value a p.left), cross (swap hac)]
    exact (aux x y hx hy).trans (mul_le_mul_of_nonneg_right
      (lift_offer hb hd hX hL (swap hac) h₂) (ends l).1.le)

/-- At positive normalized log price, the two complementary tests
force both a separating half-integer and a lower bound on its scale. -/
theorem product_scale {u h x y S T Z : ℝ} (hp : 0 < h)
    (h₁ : h ≤ x + u * (T-S)) (h₂ : h ≤ y + u * (T-(Z-S)))
    (hxy : x+y ≤ 0) (ht : 2*T-Z = 0 ∨ 2*T-Z = 1) :
    2*T-Z = 1 ∧ 2*h ≤ u := by
  have hsum : 2*h ≤ u*(2*T-Z) := by linarith
  rcases ht with hzero|hone
  · rw [hzero, mul_zero] at hsum
    linarith
  · rw [hone, mul_one] at hsum
    exact ⟨hone,hsum⟩

end PQSP.Probes
