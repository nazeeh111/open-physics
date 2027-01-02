import PQSP.Spacing

/-!
The exact finite certificate for a real zero at 0 and a cluster beyond
the midpoint of [0,1]. Each ordinary root is encoded by the ratio r
of its distances to 0 and 1. Its normalized linear factor equals
(1+r)*x-r. A list of occurrences is used, including repeated values.

The maximum statements are pointwise inequalities together with the
attaining evaluations. In a comparison, u is the row not containing
the root at zero, v the other row after this zero is removed.
-/
noncomputable section
namespace PQSP.Cluster

def Sites (l : List ℝ) : Prop := ∀ r ∈ l, 1 ≤ r ∧ r ≤ 3

def value (l : List ℝ) (x : ℝ) : ℝ :=
  (l.map fun r => |(1+r)*x-r|).prod

def rate (l : List ℝ) : ℝ := (l.map fun r => 1+1/r).sum

def Cap (l : List ℝ) : Prop := l.prod ≤ Real.exp 1 * rate l

theorem split (l m : List ℝ) (x : ℝ) : value (l++m) x = value l x * value m x := by
  simp [value]

theorem identity {l u v : List ℝ} (h : l.Perm (u++v)) (x : ℝ) :
    x * value l x = value u x * (x * value v x) := by
  have e : value l x = value (u++v) x :=
    (h.map (fun r => |(1+r)*x-r|)).prod_eq
  rw [e,split]
  ring

theorem nonneg (l : List ℝ) (x : ℝ) : 0 ≤ value l x := by
  induction l with
  | nil => simp [value]
  | cons a l ih => exact mul_nonneg (abs_nonneg _) ih

theorem unit (l : List ℝ) : value l 1 = 1 := by
  induction l with
  | nil => simp [value]
  | cons r l ih =>
    change |(1+r)*1-r| * value l 1 = 1
    rw [ih,show (1+r)*1-r=1 by ring,abs_one,mul_one]

theorem site_tail {r : ℝ} {l : List ℝ} (h : Sites (r::l)) : Sites l :=
  fun u hu => h u (List.mem_cons_of_mem _ hu)

theorem left {l : List ℝ} (h : Sites l) :
    value l 0 = l.prod ∧ 1 ≤ l.prod := by
  induction l with
  | nil => simp [value]
  | cons r l ih =>
    have hr := (h r (by simp)).1
    obtain ⟨e,b⟩ := ih (site_tail h)
    rw [List.prod_cons]
    constructor
    · change |(1+r)*0-r| * value l 0 = _
      rw [e,mul_zero,zero_sub,abs_neg,abs_of_nonneg (by linarith : 0 ≤ r)]
    · exact one_le_mul_of_one_le_of_one_le hr b

theorem all_bound {l : List ℝ} (h : Sites l) {x : ℝ} (hl : 0 ≤ x) (hr : x ≤ 1) :
    value l x ≤ l.prod := by
  induction l with
  | nil => simp [value]
  | cons r l ih =>
    have h₁ := (h r (by simp)).1
    have h₂ : |(1+r)*x-r| ≤ r := by
      apply abs_le.mpr
      constructor <;> nlinarith
    rw [List.prod_cons]
    exact mul_le_mul h₂ (ih (site_tail h)) (nonneg l x) (by linarith)

theorem right_bound {l : List ℝ} (h : Sites l) {x : ℝ} (hl : 1/2 ≤ x) (hr : x ≤ 1) :
    value l x ≤ 1 := by
  induction l with
  | nil => simp [value]
  | cons r l ih =>
    obtain ⟨h₁,h₂⟩ := h r (by simp)
    have h₃ : |(1+r)*x-r| ≤ 1 := by
      apply abs_le.mpr
      constructor <;> nlinarith
    exact (mul_le_mul h₃ (ih (site_tail h)) (nonneg l x) zero_le_one).trans_eq (one_mul _)

theorem tangent {r x : ℝ} (h : 1 ≤ r) (hx : x ≤ 1/2) :
    |(1+r)*x-r| ≤ r * Real.exp (-x * (1+1/r)) := by
  have hp : 0 < r := by linarith
  have he : (1+r)*x-r ≤ 0 := by nlinarith
  rw [abs_of_nonpos he]
  calc
    _ = r * (-x * (1+1/r) + 1) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hp.le

theorem taper {l : List ℝ} (h : Sites l) {x : ℝ} (hx : x ≤ 1/2) :
    value l x ≤ l.prod * Real.exp (-x * rate l) := by
  induction l with
  | nil => simp [value,rate]
  | cons r l ih =>
    have ht := tangent (h r (by simp)).1 hx
    have hn : 0 ≤ r := by linarith [(h r (by simp)).1]
    have ha := mul_le_mul ht (ih (site_tail h)) (nonneg l x)
      (mul_nonneg hn (Real.exp_pos _).le)
    change |(1+r)*x-r| * value l x ≤ (r*l.prod)*Real.exp (-x*((1+1/r)+rate l))
    rw [mul_add,Real.exp_add,mul_mul_mul_comm]
    exact ha

theorem cap_bound {l : List ℝ} (h : Sites l) (hc : Cap l)
    {x : ℝ} (hx : 0 ≤ x) (hr : x ≤ 1) : x * value l x ≤ 1 := by
  rcases le_total x (1/2) with k|k
  · apply (mul_le_mul_of_nonneg_left (taper h k) hx).trans
    unfold Cap at hc
    calc
      _ ≤ x * (Real.exp 1 * rate l * Real.exp (-x * rate l)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le) hx
      _ = (x*rate l)*Real.exp (1-x*rate l) := by
        rw [sub_eq_add_neg,Real.exp_add,neg_mul]
        ring
      _ ≤ Real.exp (x*rate l-1) * Real.exp (1-x*rate l) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        linarith [Real.add_one_le_exp (x*rate l-1)]
      _ = 1 := by rw [← Real.exp_add,show x*rate l-1+(1-x*rate l)=0 by ring,Real.exp_zero]
  · exact (mul_le_mul hr (right_bound h k hr) (nonneg l x) zero_le_one).trans_eq (one_mul _)

def discount (c : ℝ) (l : List ℝ) : ℝ :=
  (l.map fun x => min 1 (x/c)).prod

theorem disc_le {l : List ℝ} (h : Sites l) {c : ℝ} (hc : 1 ≤ c) :
    0 ≤ discount c l ∧ discount c l ≤ 1 ∧ discount c l * c^l.length ≤ l.prod := by
  induction l with
  | nil => simp [discount]
  | cons r l ih =>
    have hp : 0 < c := by linarith
    have ht : 0 ≤ r := by linarith [(h r (by simp)).1]
    have hn : 0 ≤ min 1 (r/c) := le_min zero_le_one (div_nonneg ht hp.le)
    obtain ⟨k,l₁,l₂⟩ := ih (site_tail h)
    refine ⟨mul_nonneg hn k, (mul_le_mul (min_le_left _ _) l₁ k zero_le_one).trans_eq
      (one_mul _), ?_⟩
    rw [List.prod_cons,List.length_cons,pow_succ']
    change (min 1 (r/c) * discount c l) * (c*c^l.length) ≤ _
    rw [mul_mul_mul_comm]
    exact mul_le_mul ((le_div_iff₀ hp).mp (min_le_right _ _)) l₂
      (mul_nonneg k (by positivity)) ht

theorem disc_exact {l : List ℝ} {c : ℝ} (hc : 1 ≤ c) (h : ∀ r ∈ l, r ≤ c) :
    discount c l * c^l.length = l.prod := by
  induction l with
  | nil => simp [discount]
  | cons r l ih =>
    have hp : 0 < c := by linarith
    have hl := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [List.prod_cons,List.length_cons,pow_succ']
    change (min 1 (r/c) * discount c l) * (c*c^l.length) = _
    rw [mul_mul_mul_comm,hl,min_eq_right ((div_le_one hp).mpr (h r (by simp))),
        div_mul_cancel₀ _ hp.ne']

theorem disc_one {l : List ℝ} {c : ℝ} (hc : 1 ≤ c) (h : ∀ r ∈ l, c ≤ r) :
    discount c l = 1 := by
  induction l with
  | nil => simp [discount]
  | cons r l ih =>
    have hp : 0 < c := by linarith
    have hl := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    change min 1 (r/c) * discount c l = _
    rw [hl,min_eq_left ((one_le_div hp).mpr (h r (by simp))),one_mul]

theorem least {a b u v : List ℝ} {c : ℝ} (hc : 1 ≤ c) (hu : Sites (u++v))
    (hl : ∀ r ∈ a, r ≤ c) (hr : ∀ r ∈ b, c ≤ r)
    (he : (a++b).Perm (u++v)) (hn : a.length ≤ u.length) :
    a.prod ≤ u.prod := by
  have e : discount c a * discount c b = discount c u * discount c v := by
    have h := (he.map (fun x => min 1 (x/c))).prod_eq
    simpa [discount] using h
  obtain ⟨d,_,bound⟩ := disc_le (l:=u) (fun r h => hu r (by simp [h])) hc
  have k := (disc_le (l:=v) (fun r h => hu r (by simp [h])) hc).2.1
  rw [disc_one hc hr,mul_one] at e
  calc
    _ = discount c a * c^a.length := (disc_exact hc hl).symm
    _ ≤ discount c u * c^a.length := by
      rw [e]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right d k) (by positivity)
    _ ≤ discount c u * c^u.length := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc hn) d
    _ ≤ _ := bound

theorem optimal {a b : List ℝ} {c : ℝ} (h : Sites (a++b)) (hc : 1 ≤ c)
    (hl : ∀ r ∈ a, r ≤ c) (hr : ∀ r ∈ b, c ≤ r) (hfull : Cap (a++b)) (hb : Cap b)
    (hlen : a.length ≤ b.length+1) (hlen' : b.length ≤ a.length) :
    (a.length ≤ b.length+1 ∧ b.length ≤ a.length) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → x * value (a++b) x ≤ 1) ∧
    1 * value (a++b) 1 = 1 ∧
    value a 0 * (1 * value b 1) = a.prod ∧
    (∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
       value a x * (y * value b y) ≤ a.prod) ∧
    ∀ u v, (a++b).Perm (u++v) → u.length ≤ v.length+2 →
      v.length ≤ u.length → a.prod ≤ value u 0 * (1 * value v 1) := by
  have sa : Sites a := fun r hr => h r (by simp [hr])
  have sb : Sites b := fun r hr => h r (by simp [hr])
  refine ⟨⟨hlen,hlen'⟩, fun _ x y => cap_bound h hfull x y, by rw [unit,one_mul], ?_, ?_, ?_⟩
  · rw [(left sa).1,unit,one_mul,mul_one]
  · intro x y hx hx' hy hy'
    exact (mul_le_mul (all_bound sa hx hx') (cap_bound sb hb hy hy') (by
      exact mul_nonneg hy (nonneg _ _)) (zero_le_one.trans (left sa).2)).trans_eq (mul_one _)
  · intro u v he hu hv
    have st : Sites (u++v) := fun r hr => h r (he.mem_iff.mpr hr)
    have su : Sites u := fun r hr => st r (by simp [hr])
    rw [(left su).1,unit,one_mul,mul_one]
    have ht := he.length_eq
    simp only [List.length_append] at ht
    exact least hc st hl hr he (by omega)

end PQSP.Cluster
