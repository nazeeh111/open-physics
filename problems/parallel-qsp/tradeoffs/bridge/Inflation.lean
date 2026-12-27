import PQSP.Enlarge
import PQSP.Ranks

/-! Finite product estimates for enlarging all root distances at once.
The top-rank argument includes ties. No integral estimate is needed. -/
noncomputable section
open Finset PQSP PQSP.Exchange
namespace Tradeoffs.Exchange

private def fac (n : ℕ) : ℝ := (n.factorial : ℝ)

private lemma fac_pos (n : ℕ) : 0 < fac n := Nat.cast_pos.mpr (Nat.factorial_pos n)

private lemma fac_step (n : ℕ) : fac (n+1) = (n+1:ℝ) * fac n := by
  simp [fac,Nat.factorial_succ]

private lemma fac_binom (n m : ℕ) :
    ((n+m).choose m : ℝ) * fac n * fac m = fac (n+m) := by
  unfold fac
  exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n m

private lemma fac_convex (n m : ℕ) :
    fac (n+m)^2 ≤ fac n * fac (n+m+m) := by
  have h : ((n+m).choose m : ℝ) ≤ ((n+m+m).choose m : ℝ) :=
    Nat.cast_le.mpr (Nat.choose_le_choose m (Nat.le_add_right _ _))
  calc
    _ = ((n+m).choose m : ℝ) * fac n * fac m * fac (n+m) := by rw [fac_binom,sq]
    _ ≤ ((n+m+m).choose m : ℝ) * fac n * fac m * fac (n+m) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
          (fac_pos _).le) (fac_pos _).le) (fac_pos _).le
    _ = _ := by rw [← fac_binom (n+m) m]; ring

private def tail (n m : ℕ) : ℝ := fac n * fac (n+m+m) / fac (n+m)^2

private lemma tail_one (n m : ℕ) : 1 ≤ tail n m :=
  (one_le_div (pow_pos (fac_pos _) _)).mpr (fac_convex n m)

private lemma tail_zero (m : ℕ) (hm : 0 < m) : tail 0 m ≤ 4^m := by
  have e : tail 0 m = ((m+m).choose m : ℝ) := by
    unfold tail
    rw [Nat.zero_add,← fac_binom m m,show fac 0=1 by simp [fac]]
    have hp := fac_pos m
    field_simp
    ring
  rw [e, show (4:ℝ)^m = 2^(m+m) by rw [pow_add,← mul_pow]; norm_num]
  exact_mod_cast (Nat.choose_le_two_pow (m+m) m (by omega)).le

private def term (j m : ℕ) := 1 + (m:ℝ)^2 / (4*(j:ℝ)^2)

private lemma step_bound (j m : ℕ) (hj : 0 < j) :
    term j m ≤ (((j:ℝ)+m)^2 / (j*(j+(m:ℝ)+m)))^2 := by
  have hp : 0 < (j:ℝ) := by exact_mod_cast hj
  unfold term
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [show 0 ≤ (j:ℝ)^2 * (m:ℝ)^2 * (7*(j:ℝ)^2+12*j*m) by positivity]

private lemma tail_step (n m : ℕ) :
    term (n+1) m * tail (n+1) m ^ 2 ≤ tail n m ^ 2 := by
  refine (mul_le_mul_of_nonneg_right (step_bound _ m (Nat.succ_pos n))
    (sq_nonneg _)).trans ?_
  apply le_of_eq
  rw [← mul_pow]
  congr 1
  unfold tail
  rw [show n+1+m=n+m+1 by omega,show n+m+1+m=n+m+m+1 by omega,
      fac_step,fac_step,fac_step]
  push_cast
  have := fac_pos (n+m)
  have h : (0:ℝ) < n+m+1 := by positivity
  have h' : (0:ℝ) < n+m+m+1 := by positivity
  rw [show (n:ℝ)+1+m=n+m+1 by ring,show (n:ℝ)+m+1+m=n+m+m+1 by ring]
  field_simp
  ring

private lemma term_anti {i j : ℕ} (m : ℕ) (hi : 0 < i) (h : i ≤ j) :
    term j m ≤ term i m := by
  unfold term
  gcongr

variable {ι : Type*}

private lemma rank_prod (d : ι → ℝ) (m : ℕ) (s : Finset ι) :
    (∏ i ∈ s, term (lower s d i).card m) * tail s.card m ^ 2 ≤ tail 0 m ^ 2 := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hs|hs
    · simp [hs]
    obtain ⟨i,hi,hmax⟩ := exists_max_image s d hs
    have he : lower s d i = s := filter_eq_self.mpr hmax
    let t := s.erase i
    have ht : t ⊂ s := erase_ssubset hi
    have he' : s.card = t.card+1 := (card_erase_add_one hi).symm
    have hm : (∏ j ∈ t, term (lower s d j).card m) ≤
        ∏ j ∈ t, term (lower t d j).card m := by
      apply prod_le_prod (fun _ _ => by unfold term; positivity)
      intro j hj
      exact term_anti m (card_pos.mpr ⟨j,mem_lower d hj⟩)
        (card_le_card (filter_subset_filter _ ht.1))
    rw [← mul_prod_erase s _ hi,he,he',mul_right_comm]
    refine le_trans ?_ (ih t ht)
    rw [mul_comm _ (tail t.card m ^ 2)]
    exact mul_le_mul (tail_step _ _) hm (by
      exact prod_nonneg fun _ _ => by unfold term; positivity) (sq_nonneg _)


def ranked (T : ℝ → ℝ) (s : Finset ι) (d : ι → ℝ) (i : ι) :=
  T (((lower s d i).card:ℝ) / s.card)

lemma ranked_bound {s : Finset ι} {z : ι → ℂ} {B : ℝ} {x : ℝ}
    (h : values z s x ≤ B)
    (T : ℝ → ℝ) (mono : ∀ a b, 0 ≤ a → a ≤ b → T a ≤ T b)
    (bound : ∀ (q : ℝ) (j : ℕ), 0 < q → q ≤ 1 → (s.card:ℝ)*q = j →
      (∏ i ∈ s, max ‖(x:ℂ)-z i‖ (2*T q)) ≤ 2^j * B) :
    let d := fun i => ‖(x:ℂ)-z i‖
    ∏ i ∈ s, max (d i) (ranked T s d i) ≤ B := by
  classical
  intro d
  let bad := s.filter (fun i => d i < ranked T s d i)
  rcases bad.eq_empty_or_nonempty with empty | hs
  · have eq (i) (hi : i ∈ s) : max (d i) (ranked T s d i) = d i := by
      apply max_eq_left
      exact le_of_not_gt fun hh => (show i ∈ bad from mem_filter.mpr ⟨hi,hh⟩) |>
        fun hb => by rw [empty] at hb; simp at hb
    rw [prod_congr rfl eq]
    exact h
  obtain ⟨j,hj,hmax⟩ := exists_max_image bad d hs
  obtain ⟨hjs,hj'⟩ := mem_filter.mp hj
  let b := lower s d j
  let q : ℝ := b.card/(s.card:ℝ)
  have hn : 0 < (s.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨j,hjs⟩)
  have hjp : 0 < (b.card:ℝ) := rank_pos d hjs
  have hp : 0 < q := by unfold q; positivity
  have hle : q ≤ 1 := (div_le_one hn).mpr
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
  have he : (s.card:ℝ)*q = b.card := mul_div_cancel₀ _ hn.ne'
  have hb := bound _ _ hp hle he
  let c (i : ι) : ℝ := if i ∈ b then 2 else 1
  have hc : ∏ i ∈ s, c i = 2^b.card := by
    unfold c b lower
    apply Eq.trans (b := ∏ i ∈ s, if d i ≤ d j then (2:ℝ) else 1)
    · exact prod_congr rfl fun i hi => by simp [hi]
    rw [← prod_filter, prod_const]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^b.card by positivity)
  refine le_trans ?_ hb
  rw [← hc,← prod_mul_distrib]
  refine prod_le_prod (fun i _ => ?_) (fun i hi => ?_)
  · unfold c
    split <;> exact mul_nonneg (by norm_num) (le_max_of_le_left (norm_nonneg _))
  by_cases hi' : i ∈ b
  · have hij := (mem_filter.mp hi').2
    have hsub : lower s d i ⊆ b :=
      fun _ hu => mem_filter.mpr ⟨(mem_filter.mp hu).1,(mem_filter.mp hu).2.trans hij⟩
    have ht : ranked T s d i ≤ T q := by
      unfold ranked q
      apply mono _ _ (by positivity)
      have hh := card_le_card hsub
      gcongr
    change d j < T q at hj'
    rw [show c i = 2 from if_pos hi']
    refine le_max_of_le_right ?_
    exact (mul_le_mul_of_nonneg_left (max_le (hij.trans hj'.le) ht)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  · have hh : ranked T s d i ≤ d i :=
      le_of_not_gt (fun hlt => hi' (mem_filter.mpr ⟨hi,hmax i (mem_filter.mpr ⟨hi,hlt⟩)⟩))
    rw [show c i = 1 from if_neg hi',one_mul,max_eq_left hh]
    exact le_max_left _ _


lemma square_product (d : ι → ℝ) (s : Finset ι) (m : ℕ) (hm : 0 < m) :
    (∏ i ∈ s, (1+(m:ℝ)^2/(4*((lower s d i).card:ℝ)^2))) ≤ 16^m := by
  have h0 : 0 ≤ ∏ i ∈ s, term (lower s d i).card m :=
    prod_nonneg fun i _ => by unfold term; positivity
  have hp : (∏ i ∈ s, term (lower s d i).card m) ≤ 16^m := by
    calc
      _ ≤ _ := le_mul_of_one_le_right h0 (one_le_pow₀ (tail_one s.card m) (n:=2))
      _ ≤ _ := rank_prod d m s
      _ ≤ (4^m:ℝ)^2 := pow_le_pow_left₀ (zero_le_one.trans (tail_one _ _)) (tail_zero m hm) _
      _ = _ := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  exact hp

def radius (n m : ℕ) : ℝ := (m:ℝ)^2 / (96 * (n:ℝ)^2)

/-- A common additive radius costs only an exponential in m. -/
theorem simultaneous {s : Finset ι} {z : ι → ℂ} {B : ℝ}
    (h : ∀ t : ℝ, |t| ≤ 1 → values z s t ≤ B)
    {x : ℝ} (hx : |x| ≤ 1) (m : ℕ) (hm : 0 < m) :
    (∏ i ∈ s, (‖(x:ℂ)-z i‖ + radius s.card m)) ≤ 16^m * B := by
  let d := fun i => ‖(x:ℂ)-z i‖
  have hp : (∏ i ∈ s, term (lower s d i).card m) ≤ 16^m :=
    square_product d s m hm
  let T := fun q : ℝ => q^2/24
  have hd := ranked_bound (h _ hx) T (by
    intro a b ha hab
    unfold T
    gcongr) (by
      intro q j hp h1 he
      rw [show 2*T q = q^2/12 by unfold T; ring]
      exact enlarged_bound h hx hp h1 he)
  refine le_trans ?_ (mul_le_mul hp hd
    (prod_nonneg fun _ _ => le_max_of_le_left (norm_nonneg _)) (by positivity))
  rw [← prod_mul_distrib]
  refine prod_le_prod (fun _ _ => by unfold radius; positivity) fun i hi => ?_
  let j := (lower s d i).card
  have hj : 0 < (j:ℝ) := rank_pos d hi
  have hn : 0 < (s.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩)
  rw [term, add_mul,one_mul]
  apply add_le_add (le_max_left _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  unfold radius ranked T
  change _ ≤ (m:ℝ)^2 / (4 * (j:ℝ)^2) * (((j:ℝ)/s.card)^2 / 24)
  apply le_of_eq
  field_simp
  ring

end Tradeoffs.Exchange
