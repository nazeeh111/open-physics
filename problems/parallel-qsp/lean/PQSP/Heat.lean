import PQSP.Lift

/-!
Two balanced rows for paired squared distances. The two finsets of indices
in a row are independent. An index can occur on both sides when the row
gets both members of one pair. The complement gets each remaining member.
No hypothesis about agreement of the individual peaks is made.
-/
noncomputable section
namespace PQSP.Heat
open Finset
variable {ι : Type*}

/-- Compare products when every removed entry is bounded by the
threshold and each added entry is at least the threshold. -/
theorem threshold [DecidableEq ι] (v : ι → ℝ) (hv : ∀ i, 0 < v i)
    (S T : Finset ι) (c : ℝ) (hc : 1 ≤ c) (h : S.card ≤ T.card)
    (low : ∀ i ∈ S \ T, v i ≤ c) (high : ∀ i ∈ T \ S, c ≤ v i) :
    (∏ i ∈ S, v i) ≤ ∏ i ∈ T, v i := by
  let C := S ∩ T
  have hS : C ⊆ S := inter_subset_left
  have hT : C ⊆ T := inter_subset_right
  have sub : (S \ C).card ≤ (T \ C).card := by
    rw [card_sdiff hS, card_sdiff hT]
    exact Nat.sub_le_sub_right h _
  have h₁ : (∏ i ∈ S \ C, v i) ≤ c ^ (S \ C).card := by
    rw [← prod_const]
    apply prod_le_prod (fun i _ => (hv i).le)
    intro i hi
    obtain ⟨hiS, hiC⟩ := mem_sdiff.mp hi
    exact low i (mem_sdiff.mpr ⟨hiS, fun hiT => hiC (mem_inter.mpr ⟨hiS, hiT⟩)⟩)
  have h₂ : c ^ (T \ C).card ≤ ∏ i ∈ T \ C, v i := by
    rw [← prod_const]
    apply prod_le_prod (fun _ _ => zero_le_one.trans hc)
    intro i hi
    obtain ⟨hiT, hiC⟩ := mem_sdiff.mp hi
    exact high i (mem_sdiff.mpr ⟨hiT, fun hiS => hiC (mem_inter.mpr ⟨hiS, hiT⟩)⟩)
  have h₃ := (h₁.trans (pow_le_pow_right₀ hc sub)).trans h₂
  rw [← prod_sdiff hS, ← prod_sdiff hT]
  exact mul_le_mul_of_nonneg_right h₃ (prod_nonneg fun i _ => (hv i).le)

def Q (a h : ι → ℝ) (i : ι) (x : ℝ) : ℝ := (x + a i)^2 + h i

def side (a h : ι → ℝ) (S : Finset ι) (x : ℝ) : ℝ := ∏ i ∈ S, Q a h i x

def row (a h : ι → ℝ) (S T : Finset ι) (x : ℝ) : ℝ :=
  side a h S x * side a h T (-x)

def peak (a h : ι → ℝ) (S T : Finset ι) : ℝ :=
  max (row a h S T 1) (row a h S T (-1))

def gain (a h : ι → ℝ) (i : ι) : ℝ := Q a h i 1 / Q a h i (-1)

variable (a h : ι → ℝ)

theorem side_pos (hh : ∀ i, 0 < h i) (S : Finset ι) (x : ℝ) :
    0 < side a h S x :=
  prod_pos (fun i _ => add_pos_of_nonneg_of_pos (sq_nonneg (x+a i)) (hh i))

theorem row_pos (hh : ∀ i, 0 < h i) (S T : Finset ι) (x : ℝ) :
    0 < row a h S T x :=
  mul_pos (side_pos a h hh S x) (side_pos a h hh T (-x))

theorem flip (S T : Finset ι) (x : ℝ) :
    row a h S T (-x) = row a h T S x := by
  simp only [row, neg_neg, mul_comm]

theorem right_bound (ha : ∀ i, |a i| ≤ 1/2) (hh : ∀ i, 0 < h i)
    (S T : Finset ι) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    row a h S T x ≤ row a h S T 1 := by
  have hS : side a h S x ≤ side a h S 1 := by
    apply prod_le_prod (fun i _ => (add_pos_of_nonneg_of_pos (sq_nonneg _) (hh i)).le)
    intro i _
    have hneg : - a i ≤ 1/2 := (neg_le_abs _).trans (ha i)
    simpa only [Q, sub_neg_eq_add] using
      PQSP.Lift.estimate_end x (-a i) (h i) hx hx' hneg
  have hT : side a h T (-x) ≤ side a h T (-1) := by
    apply prod_le_prod (fun i _ => (add_pos_of_nonneg_of_pos (sq_nonneg _) (hh i)).le)
    intro i _
    have hpos : a i ≤ 1/2 := (le_abs_self _).trans (ha i)
    unfold Q
    nlinarith [PQSP.Lift.estimate_end x (a i) (h i) hx hx' hpos]
  exact mul_le_mul hS hT (side_pos a h hh T (-x)).le (side_pos a h hh S 1).le

/-- The true maximum of each squared product on the entire interval. -/
theorem peak_correct (ha : ∀ i, |a i| ≤ 1/2) (hh : ∀ i, 0 < h i)
    (S T : Finset ι) :
    IsGreatest (row a h S T '' Set.Icc (-1 : ℝ) 1) (peak a h S T) := by
  constructor
  · rcases le_total (row a h S T 1) (row a h S T (-1)) with hle | hle
    · exact ⟨-1, by norm_num, (max_eq_right hle).symm⟩
    · exact ⟨1, by norm_num, (max_eq_left hle).symm⟩
  · rintro _ ⟨x, ⟨l, u⟩, rfl⟩
    rcases le_total 0 x with hx | hx
    · exact le_max_of_le_left (right_bound a h ha hh S T x hx u)
    · apply le_max_of_le_right
      rw [flip, ← neg_neg x, flip]
      simpa only [neg_neg] using
        right_bound a h ha hh T S (-x) (by linarith) (by linarith)

theorem gain_pos (hh : ∀ i, 0 < h i) (i : ι) : 0 < gain a h i :=
  div_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (hh i))
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (hh i))

theorem ratio (hh : ∀ i, 0 < h i) (S T : Finset ι) :
    row a h S T 1 / row a h S T (-1) =
      (∏ i ∈ S, gain a h i) / ∏ i ∈ T, gain a h i := by
  have a₀ := side_pos a h hh S (-1)
  have b₀ := side_pos a h hh T 1
  have c₀ := side_pos a h hh T (-1)
  simp only [gain, prod_div_distrib]
  change row a h S T 1 / row a h S T (-1) =
    (side a h S 1 / side a h S (-1)) / (side a h T 1 / side a h T (-1))
  simp only [row, neg_neg]
  field_simp

variable [Fintype ι] [DecidableEq ι]

def price (S T : Finset ι) : ℝ :=
  peak a h S T * peak a h Sᶜ Tᶜ / peak a h univ univ

theorem product_identity (S T : Finset ι) (x : ℝ) :
    row a h S T x * row a h Sᶜ Tᶜ x = row a h univ univ x := by
  unfold row side
  rw [mul_mul_mul_comm, prod_mul_prod_compl, prod_mul_prod_compl]

omit [DecidableEq ι] in
theorem full : peak a h univ univ = row a h univ univ 1 := by
  simp only [peak, flip, max_self]

theorem exchange_rows (S T : Finset ι) :
    price a h Sᶜ Tᶜ = price a h S T := by
  simp only [price, compl_compl, mul_comm]

theorem majority_price (hh : ∀ i, 0 < h i) (S T : Finset ι)
    (maj : 1 ≤ row a h S T 1 / row a h S T (-1)) :
    price a h S T = (∏ i ∈ S, gain a h i) / ∏ i ∈ T, gain a h i := by
  have hneg := row_pos a h hh S T (-1)
  have hpos := row_pos a h hh S T 1
  have le1 := (one_le_div hneg).mp maj
  have eq : row a h S T 1 * row a h Sᶜ Tᶜ 1 =
      row a h S T (-1) * row a h Sᶜ Tᶜ (-1) := by
    rw [product_identity, product_identity, flip]
  have le2 : row a h Sᶜ Tᶜ 1 ≤ row a h Sᶜ Tᶜ (-1) := by
    apply le_of_mul_le_mul_left _ hneg
    exact (mul_le_mul_of_nonneg_right le1 (row_pos a h hh Sᶜ Tᶜ 1).le).trans eq.le
  unfold price
  rw [full, ← product_identity a h S T 1, eq, ← ratio a h hh S T]
  have other := row_pos a h hh Sᶜ Tᶜ (-1)
  unfold peak
  rw [max_eq_left le1, max_eq_right le2]
  field_simp
  ring

def target (A : Finset ι) := (∏ i ∈ A, gain a h i) / ∏ i ∈ Aᶜ, gain a h i

theorem lower (hh : ∀ i, 0 < h i) (A : Finset ι) (c : ℝ)
    (hc : 1 ≤ c) (hsmall : ∀ i ∈ A, gain a h i ≤ c)
    (hbig : ∀ i ∈ Aᶜ, c ≤ gain a h i)
    (S T : Finset ι) (hs : A.card ≤ S.card) (ht : T.card ≤ Aᶜ.card) :
    target a h A ≤ (∏ i ∈ S, gain a h i) / ∏ i ∈ T, gain a h i := by
  have v := gain_pos a h hh
  have l := threshold (gain a h) v A S c hc hs
    (fun i hi => hsmall i (mem_sdiff.mp hi).1)
    (fun i hi => hbig i (mem_compl.mpr (mem_sdiff.mp hi).2))
  have u := threshold (gain a h) v T Aᶜ c hc ht
    (fun i hi => hsmall i (by simpa using (mem_sdiff.mp hi).2))
    (fun i hi => hbig i (mem_sdiff.mp hi).1)
  exact div_le_div₀ (prod_nonneg fun i _ => (v i).le) l (prod_pos fun i _ => v i) u

/-- Minimum squared normalization cost over all balanced rows. A is
the lower half of the gains, including the middle element. -/
theorem optimal (hh : ∀ i, 0 < h i) (q : ℕ) (odd : Fintype.card ι = 2*q+1)
    (A : Finset ι) (size : A.card = q+1) (c : ℝ) (hc : 1 ≤ c)
    (hsmall : ∀ i ∈ A, gain a h i ≤ c)
    (hbig : ∀ i ∈ Aᶜ, c ≤ gain a h i)
    (hprice : 1 ≤ target a h A) :
    IsLeast {y | ∃ S T : Finset ι, S.card + T.card = Fintype.card ι ∧
      price a h S T = y} (target a h A) := by
  have comp : Aᶜ.card = q := by rw [card_compl, odd, size]; omega
  have attain : price a h A Aᶜ = target a h A := by
    apply majority_price a h hh
    rw [ratio a h hh]
    exact hprice
  have hmain : ∀ S T : Finset ι, A.card ≤ S.card → T.card ≤ Aᶜ.card →
      target a h A ≤ price a h S T := by
    intro S T hs ht
    have hx := lower a h hh A c hc hsmall hbig S T hs ht
    have hy := hprice.trans hx
    rw [← ratio a h hh] at hy
    rw [majority_price a h hh S T hy]
    exact hx
  constructor
  · exact ⟨A, Aᶜ, by omega, attain⟩
  · rintro _ ⟨S, T, card, rfl⟩
    by_cases hs : A.card ≤ S.card
    · exact hmain S T hs (by omega)
    · rw [← exchange_rows a h S T]
      apply hmain <;> rw [card_compl] <;> omega

/-- The continuous-domain cost set for a physical instance. Quantify
over every allocation, every real test in the interval and all three
maxima. A maximum must be attained and dominate the whole range. -/
def prices : Set ℝ := {p | ∃ (S T : Finset ι) (u v w : ℝ),
    S.card + T.card = Fintype.card ι ∧
    IsGreatest (row a h S T '' Set.Icc (-1 : ℝ) 1) u ∧
    IsGreatest (row a h Sᶜ Tᶜ '' Set.Icc (-1 : ℝ) 1) v ∧
    IsGreatest (row a h univ univ '' Set.Icc (-1 : ℝ) 1) w ∧
    u*v / w = p}

/-- The exact minimum over continuous norms, including every balanced
partition of the paired occurrence list. The order statistic is supplied
as a threshold certificate, independent of how it was computed. -/
theorem continuous_optimum (ha : ∀ i, |a i| ≤ 1/2) (hh : ∀ i, 0 < h i)
    (q : ℕ) (odd : Fintype.card ι = 2*q+1)
    (A : Finset ι) (size : A.card = q+1) (c : ℝ) (hc : 1 ≤ c)
    (hsmall : ∀ i ∈ A, gain a h i ≤ c)
    (hbig : ∀ i ∈ Aᶜ, c ≤ gain a h i)
    (hprice : 1 ≤ target a h A) :
    IsLeast (prices a h) (target a h A) := by
  have hmin := optimal a h hh q odd A size c hc hsmall hbig hprice
  have htest := peak_correct a h ha hh
  constructor
  · obtain ⟨S, T, card, win⟩ := hmin.1
    exact ⟨S, T, _, _, _, card, htest S T, htest Sᶜ Tᶜ, htest univ univ, win⟩
  · rintro y ⟨S, T, u, v, w, card, hu, hv, hw, hy⟩
    rw [hu.unique (htest S T), hv.unique (htest Sᶜ Tᶜ),
        hw.unique (htest univ univ)] at hy
    exact hmin.2 ⟨S, T, card, hy⟩

end PQSP.Heat
