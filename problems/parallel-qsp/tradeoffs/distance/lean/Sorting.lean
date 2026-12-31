import Endpoints
import Slack

/-!
# Exact costs for regular and marker roots

Each occurrence is a complex number and a slot is an actual pair of
lists of these numbers. The norm used here is a supremum over all real
points of the closed interval.
-/

noncomputable section
namespace Ordinary

def complexModel (s : ℝ) (h : 6 ≤ s) : Model ℂ where
  value := factor
  wt := weight
  marker := Marker s
  regular := Regular s
  s := s
  scale := h
  leftM := limitFactor s
  leftR := fun y => Real.exp (rate s y)
  nn := factor_nn
  norm := by
    intro z hz
    have hd : 0 < ‖1-z‖ := hz.elim
      (fun e => (marker_info h e).2.2) reg_den
    rw [factor, Complex.ofReal_one, div_self hd.ne']
  right := by
    intro z hz x hx hx'
    rcases hz with he | he
    · exact right_bound (marker_info h he).1 hx hx' (marker_info h he).2.2
    · exact right_bound he.2.1 hx hx' (reg_den he)
  high := fun _ hz => weight_ge hz
  low := by
    intro z _
    simp [factor, weight]
  upper := by
    intro z hz y hy hy'
    apply (left_decay hz hy hy').trans
    exact mul_le_of_le_one_right (zero_le_one.trans (weight_ge hz))
      (Real.exp_le_one_iff.mpr (by linarith))
  left := by
    intro y hy hy'
    exact ⟨(limit_range h hy hy').1, (Real.exp_pos _).le,
      fun _ hz => marker_decay h hz hy,
      fun _ hz => regular_decay h hz hy hy',
      fun _ _ hl => many_limit h hy hy' hl⟩

/-- Product of normalized linear factors evaluated on the real line. -/
def rootProduct (xs : List ℂ) (x : ℝ) : ℂ :=
  (xs.map (fun z => ((x : ℂ) - z) / (1-z))).prod

theorem norm_rootProduct (xs : List ℂ) (x : ℝ) :
    ‖rootProduct xs x‖ = mass (factor x) xs := by
  induction xs with
  | nil => simp [rootProduct, mass]
  | cons z zs ih =>
    rw [mass_cons, ← ih]
    unfold rootProduct
    rw [List.map_cons, List.prod_cons, norm_mul, norm_div]
    rfl

def intervalNorm (a : Row ℂ ℂ) : ℝ :=
  sSup ((fun x => ‖rootProduct (a.markers ++ a.items) x‖) '' Set.Icc (-1:ℝ) 1)

theorem interval_eq {s : ℝ} (h : 6 ≤ s) :
    intervalNorm = height (complexModel s h) := by
  funext a
  have he : (fun x => ‖rootProduct (a.markers ++ a.items) x‖) =
      profile (complexModel s h) a := by
    funext x
    rw [norm_rootProduct, mass_append]
    rfl
  rw [intervalNorm, he]
  rfl

/-- A factorization cost, including the norm in the denominator. -/
def costs (caps : List ℕ) (ms xs : List ℂ) : Set ℝ :=
  {t : ℝ | ∃ rs, Fits caps ms xs rs ∧
    t = mass intervalNorm rs / intervalNorm ⟨ms,xs⟩}

theorem cost_eq_prices {s : ℝ} (h : 6 ≤ s) (caps : List ℕ) (ms xs : List ℂ) :
    costs caps ms xs = prices (complexModel s h) caps ms xs := by
  unfold costs
  rw [interval_eq h]
  rfl

/-- The full list has continuous norm exactly one. -/
theorem norm_one {s : ℝ} {ms xs : List ℂ} (h : 6 ≤ s)
    (hm : ∀ z ∈ ms, Marker s z) (hx : ∀ z ∈ xs, Regular s z)
    (he : ((ms.length + xs.length : ℕ) : ℝ) = ms.length * s) :
    intervalNorm ⟨ms,xs⟩ = 1 := by
  rw [interval_eq h]
  apply marked_peak _ ⟨hm,hx⟩
  change (xs.length : ℝ) ≤ ms.length*s
  rw [← he, Nat.cast_add]
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

/-- The exact optimum for unequal caps, ordered from largest to smallest. -/
theorem sorted_cost {s : ℝ} {ms xs : List ℂ} {caps : List ℕ} (h : 6 ≤ s)
    (hm : ∀ z ∈ ms, Marker s z) (hx : ∀ z ∈ xs, Regular s z)
    (he : ((ms.length + xs.length : ℕ) : ℝ) = ms.length * s)
    (hs : xs.Pairwise (fun z w => weight z ≤ weight w))
    (ho : caps.Pairwise (· ≥ ·)) (hc : ∀ c ∈ caps, c ≤ ⌈s⌉₊)
    (ht : ms.length + xs.length ≤ caps.sum) :
    IsLeast (costs caps ms xs)
      (mass weight (xs.take (ms.length + xs.length - (caps.take ms.length).sum))) := by
  rw [cost_eq_prices h]
  apply sorted_minimum (complexModel s h) ho ht hc ⟨hm,hx⟩ _ hs
  change (xs.length : ℝ) ≤ ms.length*s
  rw [← he, Nat.cast_add]
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

/-- At prescribed degrees every slot has its specified number of factors. -/
theorem prescribed_cost {s : ℝ} {ms xs : List ℂ} {caps : List ℕ} (h : 6 ≤ s)
    (hm : ∀ z ∈ ms, Marker s z) (hx : ∀ z ∈ xs, Regular s z)
    (he : ((ms.length + xs.length : ℕ) : ℝ) = ms.length * s)
    (hs : xs.Pairwise (fun z w => weight z ≤ weight w))
    (ho : caps.Pairwise (· ≥ ·)) (hc : ∀ c ∈ caps, c ≤ ⌈s⌉₊)
    (ht : ms.length + xs.length = caps.sum) :
    IsLeast {t : ℝ | ∃ rs, Fits caps ms xs rs ∧ rs.map Row.size = caps ∧
      t = mass intervalNorm rs / intervalNorm ⟨ms,xs⟩}
      (mass weight (xs.take (ms.length + xs.length - (caps.take ms.length).sum))) := by
  rw [interval_eq h]
  apply prescribed_minimum (complexModel s h) ho ht hc ⟨hm,hx⟩ _ hs
  change (xs.length : ℝ) ≤ ms.length*s
  rw [← he, Nat.cast_add]
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

/-- Common cap of any size. No upper bound on k*q is required. -/
theorem common_cost {s : ℝ} {ms xs : List ℂ} {k q : ℕ} (h : 6 ≤ s)
    (hm : ∀ z ∈ ms, Marker s z) (hx : ∀ z ∈ xs, Regular s z)
    (he : ((ms.length + xs.length : ℕ) : ℝ) = ms.length * s)
    (hs : xs.Pairwise (fun z w => weight z ≤ weight w))
    (hk : ms.length ≤ k) (ht : ms.length + xs.length ≤ k*q) :
    IsLeast (costs (List.replicate k q) ms xs)
      (mass weight (xs.take (ms.length + xs.length - ms.length*q))) := by
  rw [cost_eq_prices h]
  exact common_minimum (complexModel s h) hk ht ⟨hm,hx⟩ he hs

/-- For any grouping, the products agree at every real input. -/
theorem product_identity {caps : List ℕ} {ms xs : List ℂ} {rs : List (Row ℂ ℂ)}
    (hf : Fits caps ms xs rs) (x : ℝ) :
    (rs.map (fun a => rootProduct (a.markers ++ a.items) x)).prod =
      rootProduct (ms ++ xs) x := by
  let f (z : ℂ) := ((x : ℂ)-z)/(1-z)
  have aux (ts : List (Row ℂ ℂ)) :
      (ts.map (fun a => rootProduct (a.markers ++ a.items) x)).prod =
      ((ts.flatMap Row.markers).map f).prod * ((ts.flatMap Row.items).map f).prod := by
    induction ts with
    | nil => simp
    | cons a ts ih =>
      rw [List.map_cons, List.prod_cons, ih]
      simp only [List.flatMap_cons, List.map_append, List.prod_append, rootProduct, f]
      ring
  rw [aux, (hf.2.1.map f).prod_eq, (hf.2.2.map f).prod_eq]
  simp [f, rootProduct]

end Ordinary
