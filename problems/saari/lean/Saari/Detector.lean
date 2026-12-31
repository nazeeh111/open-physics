import Saari.NewtonContact

/-!
# A single polynomial certificate for each finite label type

There is one auxiliary polynomial for the whole field and a chosen scalar
observable. On the zero set of the observable its derivative is at least the
sum of the squares of a determining list of jets. This does not assume
compactness, a lower bound for a positive deficit, or a bound on the masses.

A state whose inertia stays constant has zero derivative of this auxiliary
polynomial. To infer a positive derivative on a positive-deficit level one
still needs to rule out all nonrigid constant-inertia solutions there.
-/

noncomputable section
open MvPolynomial Finset Set

namespace Saari.Contact
variable {σ : Type*}

def energy (f : ℕ → Poly σ) (n : ℕ) (y : σ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (eval y (f i))^2

private theorem close_from [Finite σ] (f : ℕ → Poly σ) (cut : ℕ) :
    ∃ n : ℕ, cut ≤ n ∧ ∀ i ≤ n,
      ∃ c : ℕ → Poly σ, ∑ j ∈ Finset.range (n+1), c j * f j = f (i+1) := by
  let I : ℕ →o Ideal (Poly σ) :=
    ⟨fun k => Ideal.span (Set.range (fun i : Fin (k+1) => f i.val)), by
      intro i j hij
      apply Ideal.span_mono
      rintro _ ⟨a, rfl⟩
      exact ⟨⟨a.val, lt_of_lt_of_le a.isLt (Nat.add_le_add_right hij 1)⟩, rfl⟩⟩
  obtain ⟨m, hm⟩ := monotone_stabilizes_iff_noetherian.mpr
    (isNoetherianRing_iff.mp (inferInstance : IsNoetherianRing (MvPolynomial σ ℝ))) I
  let n := max m cut
  have hmn : m ≤ n := le_max_left _ _
  refine ⟨n, le_max_right _ _, fun i hi => ?_⟩
  have h : f (i+1) ∈ I n := by
    rw [← hm n hmn, hm (n+1) (hmn.trans (Nat.le_succ n))]
    exact Ideal.subset_span (show f (i+1) ∈ Set.range (fun j : Fin (n+1+1) => f j.val)
      from ⟨⟨i+1, Nat.succ_lt_succ (Nat.lt_succ_of_le hi)⟩,rfl⟩)
  obtain ⟨b,hb⟩ : ∃ b : Fin (n+1) → Poly σ, ∑ j, b j * f j.val = f (i+1) :=
    Ideal.mem_span_range_iff_exists_fun.mp h
  refine ⟨fun j => if hj : j < n+1 then b ⟨j,hj⟩ else 0, ?_⟩
  rw [← Fin.sum_univ_eq_sum_range]
  simpa only [dif_pos (Fin.isLt _), Fin.eta] using hb

private theorem young (b : ℕ → ℝ) (f : ℕ → Poly σ) (n : ℕ) (y : σ → ℝ) (x : ℝ) :
    -((∑ j ∈ Finset.range n, (b j)^2) * x^2) ≤
      x * (∑ j ∈ Finset.range n, b j * eval y (f j)) + energy f n y := by
  unfold energy
  rw [sum_mul, mul_sum, ← sum_add_distrib, ← sum_neg_distrib]
  apply sum_le_sum
  intro j _
  nlinarith only [sq_nonneg (b j * x + eval y (f j)), sq_nonneg (b j * x),
    sq_nonneg (eval y (f j))]

private theorem accumulate (F : σ → Poly σ) (p : Poly σ) (n : ℕ)
    (closed : ∀ i ≤ n, ∃ c : ℕ → Poly σ,
      ∑ j ∈ Finset.range (n+1), c j * jet F p j = jet F p (i+1))
    (k : ℕ) (hk : k ≤ n) (A : Poly σ) :
    ∃ W Q : Poly σ,
    (∀ (S : Set ℝ) (x : ℝ → σ → ℝ), Follows F S x → ∀ t ∈ S,
       HasDerivWithinAt (fun r => eval (x r) W) (eval (x t) Q) S t) ∧
    (∀ y, eval y p = 0 →
       ((n:ℝ)+1)*energy (jet F p) k y + eval y A * (eval y (jet F p k))^2 ≤
         eval y Q + (k:ℝ)*energy (jet F p) (n+1) y) ∧
    (∀ y, (∀ i ≤ n, eval y (jet F p i) = 0) → eval y Q = 0) := by
  induction k generalizing A with
  | zero =>
    refine ⟨0,0, ?_, ?_, fun _ _ => map_zero _⟩
    · intro S x _ t _
      simpa using hasDerivWithinAt_const t S (0 : ℝ)
    · intro y hy
      simp [energy, jet, hy]
  | succ k ih =>
    let f := jet F p
    obtain ⟨c,hc⟩ := closed (k+1) hk
    let d := along F A
    let b (i : ℕ) := A * c i + if i = k+1 then d else 0
    let B := ∑ i ∈ Finset.range (n+1), b i ^ 2
    have hkn : k ≤ n := (Nat.le_succ k).trans hk
    obtain ⟨W,Q,hW,hQ,hZ⟩ := ih hkn (C ((n:ℝ)+1) + B)
    have factor (y : σ → ℝ) :
        ∑ i ∈ Finset.range (n+1), eval y (b i) * eval y (f i) =
          eval y A * eval y (f (k+1+1)) + eval y d * eval y (f (k+1)) := by
      have h := congrArg (eval y) hc
      simp only [map_sum,map_mul] at h
      change ∑ j ∈ Finset.range (n+1), eval y (c j) * eval y (f j) =
        eval y (f (k+1+1)) at h
      have hm : k+1 ∈ Finset.range (n+1) := mem_range.mpr (Nat.lt_succ_of_le hk)
      have heval (i : ℕ) : eval y (if i = k+1 then d else 0) =
          if i = k+1 then eval y d else 0 := by
        by_cases hi : i = k+1 <;> simp [hi]
      simp only [b, map_add, map_mul, heval, add_mul, ite_mul, zero_mul,
        sum_add_distrib, mul_assoc, ← mul_sum, sum_ite_eq', if_pos hm, h]
    let Z := Q + A * (f (k+1))^2 + f k * (A * f (k+1+1) + d * f (k+1))
    refine ⟨W+A*f k*f (k+1),Z,?_,?_,?_⟩
    · intro S x hx t ht
      have h := (hW S x hx t ht).add
        (((hx.deriv A ht).mul (hx.jet_deriv p k ht)).mul (hx.jet_deriv p (k+1) ht))
      simp only [f, map_add, map_mul]
      refine h.congr_deriv ?_
      simp only [Z,d,f,map_add,map_mul,map_pow]
      ring
    · intro y hy
      have hl := young (fun i => eval y (b i)) f (n+1) y (eval y (f k))
      rw [factor y] at hl
      have he := hQ y hy
      simp only [B, map_add, eval_C, map_sum, map_pow] at he
      have hstep : energy f (k+1) y = energy f k y + (eval y (f k))^2 :=
        Finset.sum_range_succ _ _
      simp only [Z, map_add, map_mul, map_pow, Nat.cast_succ]
      change ((n : ℝ)+1)*energy f (k+1) y + eval y A * (eval y (f (k+1)))^2 ≤ _
      rw [hstep]
      change ((n:ℝ)+1)*energy f k y + _ ≤ _ at he
      dsimp only [f] at *
      linarith only [hl, he]
    · intro y hy
      simp only [Z, map_add, map_mul, map_pow, hZ y hy, f, hy k hkn, hy (k+1) hk,
        zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, zero_mul, add_zero]

/-- One polynomial derivative detects nonconstant trajectories at any zero
of the observable. The uniqueness assumption is only for the reverse direction. -/
theorem polynomial_detector [Finite σ] (F : σ → Poly σ) (p : Poly σ) :
    ∃ W Q : Poly σ, ∀ (S : Set ℝ) (x : ℝ → σ → ℝ), Follows F S x →
      Convex ℝ S → (interior S).Nonempty → ∀ t ∈ S,
       HasDerivWithinAt (fun r => eval (x r) W) (eval (x t) Q) S t ∧
       (eval (x t) p = 0 → 0 ≤ eval (x t) Q ∧
          (eval (x t) Q = 0 ↔ ∀ r ∈ S, eval (x r) p = 0)) := by
  obtain ⟨cut,hcut⟩ := finite_test F p
  obtain ⟨n,hn,hc⟩ := close_from (jet F p) cut
  obtain ⟨W,Q,hW,hQ,hZ⟩ := accumulate F p n hc n le_rfl (C ((n:ℝ)+1))
  refine ⟨W,Q,fun S x hx hs hS t ht => ⟨hW S x hx t ht,fun hp => ?_⟩⟩
  have he := hQ (x t) hp
  rw [eval_C, ← mul_add, ← show energy (jet F p) (n+1) (x t) =
        energy (jet F p) n (x t) + (eval (x t) (jet F p n))^2 from
          Finset.sum_range_succ _ _] at he
  have hle : energy (jet F p) (n+1) (x t) ≤ eval (x t) Q := by linarith only [he]
  have hnon : 0 ≤ energy (jet F p) (n+1) (x t) :=
    sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨hnon.trans hle, fun hz => hcut S x hx hs t ht (fun i hi => ?_), fun hz => ?_⟩
  · have hi' := (show i ≤ n from hi.trans hn)
    have h1 : (eval (x t) (jet F p i))^2 ≤ energy (jet F p) (n+1) (x t) :=
      single_le_sum (f := fun j => (eval (x t) (jet F p j))^2)
        (fun _ _ => sq_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hi'))
    exact (sq_nonpos_iff _).mp (h1.trans (hle.trans hz.le))
  · have h (i : ℕ) : ∀ r ∈ S, eval (x r) (jet F p i) = 0 := by
      induction i with
      | zero => exact hz
      | succ i ih =>
        exact fun r hr => Saari.Mechanics.zero_derivative_of_constant hs hS ih hr
          (hx.jet_deriv p i hr)
    exact hZ (x t) (fun i _ => h i t ht)

end Saari.Contact

namespace Saari.NewtonContact
open Saari.Mechanics Saari.Contact

/-- The polynomials are uniform over the target inertia, gravity, masses
and phase states at a fixed body count. -/
theorem inertia_detector (ι : Type*) [Fintype ι] :
    ∃ W Q : Poly (Coord ι), ∀ {G I : ℝ} {m : ι → ℝ} {S : Set ℝ}
      {q v : ℝ → ι → Space}, SolutionOn G m S q v → ∀ t ∈ S,
       let y := fun r => state G I m (centered m (q r)) (centered m (v r))
       HasDerivWithinAt (fun r => eval (y r) W) (eval (y t) Q) S t ∧
       (inertia m (centered m (q t)) = I → 0 ≤ eval (y t) Q ∧
           (eval (y t) Q = 0 ↔ ∀ r ∈ S, inertia m (centered m (q r)) = I)) := by
  obtain ⟨W,Q,h⟩ := polynomial_detector (field (ι := ι)) observable
  refine ⟨W,Q, fun {G I m S q v} sol t ht => ?_⟩
  have hd := h S _ (lifted sol.toCentered I) sol.interval sol.nondegenerate t ht
  have he (r : ℝ) : eval (state G I m (centered m (q r)) (centered m (v r))) observable =
      inertia m (centered m (q r)) - I := zeroth (G := G) (I := I) (v := v) r
  simpa only [he, sub_eq_zero] using hd

end Saari.NewtonContact
