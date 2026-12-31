import QubitCapacity.Sharp
import Mathlib.Algebra.Ring.Fin
import Mathlib.Data.Fintype.Perm

open Real Finset QubitCapacity.Shell QubitCapacity.Sharp

namespace QubitCapacity.Symplectic

noncomputable section

variable {n : ℕ}

def letter (p q : Pauli) : Fin 2 := p.1 * q.2 - p.2 * q.1

/-- The Pauli commutation form over the two-element field. -/
def form (x y : Word n) : Fin 2 := ∑ i, letter (x i) (y i)

private theorem bit_cases : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide

private theorem add_self (x : Word n) : x + x = 0 := by
  have h : ∀ a : Pauli, a + a = 0 := by decide
  funext i
  exact h (x i)

theorem form_symm (x y : Word n) : form x y = form y x := by
  have h : ∀ a b : Pauli, letter a b = letter b a := by decide
  exact sum_congr rfl fun i _ => h (x i) (y i)

theorem form_self (x : Word n) : form x x = 0 := by
  have h : ∀ a : Pauli, letter a a = 0 := by decide
  exact sum_eq_zero fun i _ => h (x i)

theorem form_add_left (x y z : Word n) : form (x + y) z = form x z + form y z := by
  have h : ∀ a b c : Pauli, letter (a + b) c = letter a c + letter b c := by decide
  unfold form
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => h (x i) (y i) (z i)

theorem form_add_right (x y z : Word n) : form x (y + z) = form x y + form x z := by
  rw [form_symm, form_add_left, form_symm y, form_symm z]

theorem form_nondegenerate {x : Word n} (hx : x ≠ 0) : ∃ y, form x y = 1 := by
  have h : ∀ a : Pauli, a ≠ 0 → ∃ b : Pauli, letter a b = 1 := by decide
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  obtain ⟨b, hb⟩ := h (x i) hi
  refine ⟨fun j => if j = i then b else 0, ?_⟩
  unfold form
  rw [sum_eq_single i]
  · simpa only [↓reduceIte] using hb
  · intro j _ hji
    simp [hji, letter]
  · simp

private theorem common_direction {x y : Word n} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ z, form x z = 1 ∧ form y z = 1 := by
  obtain ⟨u, hu⟩ := form_nondegenerate hx
  obtain ⟨v, hv⟩ := form_nondegenerate hy
  rcases bit_cases (form y u) with hyu | hyu
  · rcases bit_cases (form x v) with hxv | hxv
    · exact ⟨u + v, by rw [form_add_right, hu, hxv, add_zero],
        by rw [form_add_right, hyu, hv, zero_add]⟩
    · exact ⟨v, hxv, hv⟩
  · exact ⟨u, hu, hyu⟩

/-- Binary symplectic transvection in direction `v`. -/
def twist (v x : Word n) : Word n := if form x v = 0 then x else x + v

theorem twist_involutive (v : Word n) : Function.Involutive (twist v) := by
  intro x
  by_cases h : form x v = 0
  · simp [twist, h]
  · simp [twist, h, form_add_left, form_self, add_assoc, add_self]

theorem twist_add (v x y : Word n) : twist v (x + y) = twist v x + twist v y := by
  have ht : (1 : Fin 2) + 1 = 0 := by decide
  rcases bit_cases (form x v) with h | h <;> rcases bit_cases (form y v) with k | k
  · simp [twist, form_add_left, h, k]
  · simp [twist, form_add_left, h, k, add_assoc]
  · simp [twist, form_add_left, h, k, add_right_comm x y v]
  · simp only [twist, form_add_left, h, k, ht, one_ne_zero, ↓reduceIte]
    rw [add_add_add_comm x v y v, add_self, add_zero]

theorem twist_form (v x y : Word n) : form (twist v x) (twist v y) = form x y := by
  have ht : (1 : Fin 2) + 1 = 0 := by decide
  rcases bit_cases (form x v) with h | h <;> rcases bit_cases (form y v) with k | k <;>
    simp [twist, h, k, form_add_left, form_add_right, form_symm v y, form_self,
      add_assoc, ht]

theorem twist_moves {x y : Word n} (h : form x y = 1) : twist (x + y) x = y := by
  rw [twist, form_add_right, form_self, h, zero_add, if_neg one_ne_zero, ← add_assoc,
    add_self, zero_add]

/-- Additive Pauli permutations that preserve commutation. -/
abbrev Frame (n : ℕ) := {f : Equiv.Perm (Word n) //
  (∀ x y, f (x + y) = f x + f y) ∧ (∀ x y, form (f x) (f y) = form x y)}

instance (n : ℕ) : Nonempty (Frame n) :=
  ⟨⟨Equiv.refl _, fun _ _ => rfl, fun _ _ => rfl⟩⟩

private def precompose (v : Word n) (f : Frame n) : Frame n :=
  ⟨((twist_involutive v).toPerm (twist v)).trans f.val,
    fun x y => by
      change f.val (twist v (x + y)) = f.val (twist v x) + f.val (twist v y)
      rw [twist_add, f.property.1],
    fun x y => by
      change form (f.val (twist v x)) (f.val (twist v y)) = form x y
      rw [f.property.2, twist_form]⟩

private theorem precompose_involutive (v : Word n) : Function.Involutive (precompose v) := by
  intro f
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change f.val (twist v (twist v x)) = f.val x
  rw [twist_involutive v x]

private theorem sum_move {x y : Word n} (h : form x y = 1) (g : Word n → ℝ) :
    ∑ f : Frame n, g (f.val x) = ∑ f : Frame n, g (f.val y) := by
  symm
  apply Fintype.sum_equiv ((precompose_involutive (x+y)).toPerm (precompose (x+y)))
  intro f
  change g (f.val y) = g (f.val (twist (x+y) x))
  rw [twist_moves h]

/-- Every nonzero word has the same distribution under a uniform frame. -/
theorem orbit_sum {x y : Word n} (hx : x ≠ 0) (hy : y ≠ 0) (g : Word n → ℝ) :
    ∑ f : Frame n, g (f.val x) = ∑ f : Frame n, g (f.val y) := by
  obtain ⟨z, hz, hz'⟩ := common_direction hx hy
  exact (sum_move hz g).trans (sum_move hz' g).symm

/-- Uniform measure on all additive maps preserving the commutation form. -/
def frames (n : ℕ) : Ensemble (Frame n) where
  p _ := 1 / (Fintype.card (Frame n) : ℝ)
  nonneg _ := by positivity
  total := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div]
    exact div_self (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

private theorem orbit_average {x y : Word n} (hx : x ≠ 0) (hy : y ≠ 0) (g : Word n → ℝ) :
    (frames n).avg (fun f => g (f.val x)) = (frames n).avg (fun f => g (f.val y)) := by
  change (∑ f : Frame n, 1 / (Fintype.card (Frame n) : ℝ) * g (f.val x)) =
    ∑ f : Frame n, 1 / (Fintype.card (Frame n) : ℝ) * g (f.val y)
  rw [← mul_sum, ← mul_sum, orbit_sum hx hy g]

private theorem eq_iff_sum_zero {A : Type} [AddCommGroup A] {x y : A} (hy : y + y = 0) :
    x = y ↔ x + y = 0 :=
  ⟨fun h => by rw [h, hy], fun h => add_right_cancel (h.trans hy.symm)⟩

private theorem maps_zero {A : Type} [AddCommGroup A] {L : Word n → A}
    (hadd : ∀ x y, L (x + y) = L x + L y) : L 0 = 0 := by
  simpa only [zero_add, add_eq_left] using (hadd 0 0).symm

section Quotients

variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]

/-- A surjective additive readout has equal fibers. -/
private theorem kernel_count {L : Word n → A} (hadd : ∀ x y, L (x + y) = L x + L y)
    (hs : Function.Surjective L) :
    (Fintype.card A : ℝ) * (∑ w, if L w = 0 then (1 : ℝ) else 0) = Fintype.card (Word n) := by
  have he : ∀ a, (∑ w, if L w = 0 then (1 : ℝ) else 0) =
      ∑ w, if L w = a then (1 : ℝ) else 0 := by
    intro a
    obtain ⟨z, rfl⟩ := hs a
    have hinv : Function.Involutive (fun w : Word n => w + z) := by
      intro w
      simp only [add_assoc, add_self, add_zero]
    apply Fintype.sum_equiv (hinv.toPerm (fun w : Word n => w + z))
    intro w
    change (if L w = 0 then (1 : ℝ) else 0) = (if L (w+z) = L z then 1 else 0)
    simp [hadd]
  calc
    _ = ∑ _a : A, ∑ w, if L w = 0 then (1 : ℝ) else 0 := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    _ = ∑ a : A, ∑ w, if L w = a then (1 : ℝ) else 0 := sum_congr rfl fun a _ => he a
    _ = _ := by rw [sum_comm]; simp

/-- A uniform symplectic frame followed by any surjective additive readout
collides on two different inputs with probability at most one over the
number of output labels. -/
theorem collision {L : Word n → A} (hadd : ∀ x y, L (x + y) = L x + L y)
    (hs : Function.Surjective L) :
    CollisionBound (frames n) (fun f w => L (f.val w)) := by
  intro x y hxy
  let g : Word n → ℝ := fun w => if L w = 0 then 1 else 0
  let c := (frames n).avg (fun f => g (f.val (x + y)))
  have hz : x + y ≠ 0 := fun h => hxy ((eq_iff_sum_zero (add_self y)).mpr h)
  have hl := maps_zero hadd
  have he : (fun f : Frame n => if L (f.val x) = L (f.val y) then (1 : ℝ) else 0) =
      fun f => g (f.val (x + y)) := by
    funext f
    have hsum : L (f.val y) + L (f.val y) = 0 := by rw [← hadd, add_self, hl]
    unfold g
    simp only [f.property.1, hadd, ← eq_iff_sum_zero hsum]
  rw [he]
  have hu : ∀ w, c ≤ (frames n).avg (fun f => g (f.val w)) := by
    intro w
    by_cases hw : w = 0
    · subst w
      apply Ensemble.mono
      intro f
      rw [maps_zero f.property.1]
      simp only [g, hl, ↓reduceIte]
      split <;> norm_num
    · exact (orbit_average hz hw g).le
  have hc : 0 < (Fintype.card (Word n) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (mul_le_mul_left hc).mp
  rw [mul_one_div]
  calc
    _ = ∑ _w : Word n, c := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ ∑ w, (frames n).avg (fun f => g (f.val w)) := sum_le_sum fun w _ => hu w
    _ = (frames n).avg (fun f => ∑ w, g (f.val w)) := by rw [Ensemble.over_sum]
    _ = ∑ w, g w := by simp only [Equiv.sum_comp, Ensemble.const]
    _ = _ := by
      apply (eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')).mpr
      rw [mul_comm]
      exact kernel_count hadd hs

end Quotients

variable {c : ℕ}

abbrev Syndrome (c : ℕ) := Fin c → Fin 2
abbrev Coset (n c : ℕ) := (Fin n → Fin 2) × (Fin (n-c) → Fin 2)

/-- X components on the first `c` sites. -/
def syndrome (c : ℕ) (w : Word n) : Syndrome c := fun i =>
  if h : i.val < n then (w ⟨i.val, h⟩).1 else 0

private def tailIndex (i : Fin (n-c)) : Fin n := ⟨c + i.val, by omega⟩

/-- All X components and the last `n-c` Z components. -/
def coset (c : ℕ) (w : Word n) : Coset n c :=
  (fun i => (w i).1, fun j => (w (tailIndex j)).2)

theorem syndrome_add (c : ℕ) (x y : Word n) :
    syndrome c (x + y) = syndrome c x + syndrome c y := by
  funext i
  by_cases h : i.val < n <;> simp [syndrome, h]

theorem coset_add (c : ℕ) (x y : Word n) : coset c (x + y) = coset c x + coset c y := by
  rfl

theorem syndrome_surjective (hc : c ≤ n) : Function.Surjective (syndrome (n := n) c) := by
  intro z
  refine ⟨fun i => (if h : i.val < c then z ⟨i.val, h⟩ else 0, 0), ?_⟩
  funext i
  simp [syndrome, i.isLt, i.isLt.trans_le hc]

theorem coset_surjective (n c : ℕ) : Function.Surjective (coset (n := n) c) := by
  intro z
  refine ⟨fun i => (z.1 i, if h : c ≤ i.val then z.2 ⟨i.val-c, by omega⟩ else 0), ?_⟩
  apply Prod.ext
  · rfl
  · funext i
    simp [coset, tailIndex]

theorem syndrome_card (c : ℕ) : Fintype.card (Syndrome c) = 2 ^ c := by
  simp [Syndrome, Fintype.card_fun]

theorem coset_card (hc : c ≤ n) : Fintype.card (Coset n c) = 2 ^ (2*n-c) := by
  simp only [Coset, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add]
  congr 1
  omega

private def phaseSite (i : Fin n) : Word n := fun j => if j = i then (0, 1) else 0

private theorem form_phaseSite (x : Word n) (i : Fin n) : form x (phaseSite i) = (x i).1 := by
  unfold form
  rw [sum_eq_single i]
  · simp [letter, phaseSite]
  · intro j _ hj
    simp [letter, phaseSite, hj]
  · simp

theorem syndrome_kernel (w : Word n) :
    syndrome c w = 0 ↔ ∀ i : Fin n, i.val < c → (w i).1 = 0 := by
  constructor
  · intro h i hi
    have h' := congrFun h ⟨i.val, hi⟩
    simpa [syndrome, i.isLt] using h'
  · intro h
    funext i
    by_cases hi : i.val < n
    · simpa [syndrome, hi] using h ⟨i.val, hi⟩ i.isLt
    · simp [syndrome, hi]

theorem coset_kernel (w : Word n) :
    coset c w = 0 ↔ (∀ i, (w i).1 = 0) ∧ ∀ i : Fin n, c ≤ i.val → (w i).2 = 0 := by
  constructor
  · intro h
    refine ⟨fun i => congrFun (congrArg Prod.fst h) i, ?_⟩
    intro i hi
    let j : Fin (n-c) := ⟨i.val-c, by omega⟩
    have he : tailIndex j = i := Fin.ext (by simp [j, tailIndex, Nat.add_sub_of_le hi])
    rw [← he]
    exact congrFun (congrArg Prod.snd h) j
  · rintro ⟨h₁, h₂⟩
    apply Prod.ext
    · exact funext h₁
    · exact funext fun j => h₂ (tailIndex j) (by simp [tailIndex])

private theorem canonical_dual (x : Word n) :
    syndrome c x = 0 ↔ ∀ y, coset c y = 0 → form x y = 0 := by
  rw [syndrome_kernel]
  constructor
  · intro h y hy
    obtain ⟨hp, hq⟩ := (coset_kernel y).mp hy
    apply sum_eq_zero
    intro i _
    rcases lt_or_ge i.val c with hi | hi
    · simp [letter, h i hi, hp i]
    · simp [letter, hq i hi, hp i]
  · intro h i hi
    have hz : coset c (phaseSite i) = 0 := by
      rw [coset_kernel]
      constructor
      · intro j
        by_cases hj : j = i <;> simp [phaseSite, hj]
      · intro j hj
        have hne : j ≠ i := fun e => (not_lt.mpr hj) (e.symm ▸ hi)
        simp [phaseSite, hne]
    exact (form_phaseSite x i).symm.trans (h _ hz)

/-- After rotation the syndrome still labels cosets of the symplectic
orthogonal of the finer kernel. -/
theorem dual (f : Frame n) (x : Word n) :
    syndrome c (f.val x) = 0 ↔ ∀ y, coset c (f.val y) = 0 → form x y = 0 := by
  rw [canonical_dual]
  constructor
  · intro h y hy
    rw [← f.property.2]
    exact h _ hy
  · intro h z hz
    obtain ⟨y, rfl⟩ := f.val.surjective z
    rw [f.property.2]
    exact h y hz

/-- The finer kernel is isotropic. -/
theorem commuting (f : Frame n) {x y : Word n} (hx : coset c (f.val x) = 0)
    (hy : coset c (f.val y) = 0) : form x y = 0 := by
  have hl : syndrome c (f.val x) = 0 :=
    (syndrome_kernel _).mpr (fun i _ => ((coset_kernel _).mp hx).1 i)
  exact (dual f x).mp hl y hy

def selected (n : ℕ) (q : ℝ) : ℕ := lowerDim n ⌊n * q⌋₊

def firstReadout (q : ℝ) (f : Frame n) (x : Word n) : Syndrome (selected n q) :=
  syndrome (selected n q) (f.val x)

def secondReadout (q : ℝ) (f : Frame n) (x : Word n) : Coset n (selected n q) :=
  coset (selected n q) (f.val x)

/-- A finite lower bound for the uniform ensemble of stabilizers obtained
from the initial Z coordinates. The remaining hypotheses concern only
information, with no collision or counting hypotheses. -/
theorem stabilizer_witness {r : ℕ} {q : ℝ} (hn : n = 17 * r) (hr : 0 < r)
    (hlo : 4 / 17 ≤ q) (hhi : q ≤ 1 / 4)
    {F : Frame n → (Word n → ℝ) → ℝ} (hF : ∀ f, FlagDataProcessing (F f))
    {offset : Frame n → ℝ}
    (hread : ReadoutFormula F offset (firstReadout q) (secondReadout q)) :
    ∃ f, (3 / 200 * √(n * q * (1 - q)) - 203 / 50) * log 2 - log (n + 1 : ℝ) ≤
      F f (independent n q) - F f (fixedWeight n ⌊n * q⌋₊) := by
  obtain ⟨hm, hm', _⟩ := rate_window hn hr hlo hhi
  obtain ⟨hs, hs', _⟩ := dimensions hn hm' hm
  have hc : selected n q ≤ n := by unfold selected lowerDim; omega
  have hcos : Fintype.card (Coset n (selected n q)) = 2 ^ upperDim n ⌊n * q⌋₊ := by
    rw [coset_card hc]
    congr 1
    unfold selected lowerDim
    omega
  exact lower_witness hn hr hlo hhi hF (syndrome_card _) hcos
    (collision (syndrome_add _) (syndrome_surjective hc))
    (collision (coset_add _) (coset_surjective n _)) hread

theorem stabilizer_order {r : ℕ} {q : ℝ} (hn : n = 17 * r) (hlarge : 10000000000 ≤ n)
    (hlo : 4 / 17 ≤ q) (hhi : q ≤ 1 / 4)
    {F : Frame n → (Word n → ℝ) → ℝ} (hF : ∀ f, FlagDataProcessing (F f))
    {offset : Frame n → ℝ}
    (hread : ReadoutFormula F offset (firstReadout q) (secondReadout q)) :
    ∃ f, √n / 1000 ≤ F f (independent n q) - F f (fixedWeight n ⌊n * q⌋₊) := by
  obtain ⟨f, hf⟩ := stabilizer_witness hn (by omega) hlo hhi hF hread
  exact ⟨f, (lower_order hlarge hlo hhi).trans hf⟩

/-!
## Classical information for nested readouts

A readout is a function of the error word. We prove the flag inequality
for the difference of entropies of two readouts when the finer one
determines the coarser one. The logarithmic sum inequality is derived
directly so that zero-probability fibers are covered.
-/

section Classical

variable {W A B T : Type} [Fintype W] [Fintype A] [Fintype B] [Fintype T]
variable [DecidableEq A] [DecidableEq B]

def marginal (h : W → A) (r : W → ℝ) (a : A) : ℝ :=
  ∑ w, if h w = a then r w else 0

def entropy (r : W → ℝ) : ℝ := ∑ w, r w * (-log (r w))

def information (a : W → A) (b : W → B) (r : W → ℝ) : ℝ :=
  entropy (marginal a r) - entropy (marginal b r)

private theorem marginal_sum (h : W → A) (r : W → ℝ) :
    ∑ a, marginal h r a = ∑ w, r w := by
  unfold marginal
  rw [sum_comm]
  simp

omit [Fintype A] in
private theorem marginal_nonneg {r : W → ℝ} (h : W → A) (hr : ∀ w, 0 ≤ r w) (a : A) :
    0 ≤ marginal h r a := by
  apply sum_nonneg
  intro w _
  split
  · exact hr w
  · exact le_rfl

omit [Fintype A] in
private theorem marginal_mono {r p : W → ℝ} (h : W → A) (hr : ∀ w, p w ≤ r w) (a : A) :
    marginal h p a ≤ marginal h r a := by
  apply sum_le_sum
  intro w _
  split
  · exact hr w
  · exact le_rfl

omit [Fintype A] in
private theorem marginal_ge {r : W → ℝ} (h : W → A) (hr : ∀ w, 0 ≤ r w) (w : W) :
    r w ≤ marginal h r (h w) := by
  let f := fun z => if h z = h w then r z else 0
  have hp : ∀ z ∈ (univ : Finset W), 0 ≤ f z := by
    intro z _
    unfold f
    split
    · exact hr z
    · exact le_rfl
  simpa only [marginal, f, ↓reduceIte] using single_le_sum hp (mem_univ w)

private theorem marginal_pairing (h : W → A) (r : W → ℝ) (g : A → ℝ) :
    ∑ w, r w * g (h w) = ∑ a, marginal h r a * g a := by
  symm
  calc
    _ = ∑ a, ∑ w, if h w = a then r w * g a else 0 := by
      refine sum_congr rfl ?_
      intro a _
      rw [marginal, sum_mul]
      refine sum_congr rfl ?_
      intro w _
      split <;> simp
    _ = _ := by rw [sum_comm]; simp

omit [Fintype B] in
private theorem marginal_comp (h : W → A) (g : A → B) (r : W → ℝ) :
    marginal g (marginal h r) = marginal (fun w => g (h w)) r := by
  funext b
  have hm := marginal_pairing h r (fun a => if g a = b then (1 : ℝ) else 0)
  simpa only [marginal, mul_ite, mul_one, mul_zero] using hm.symm

private theorem scalar_log_bound {x r p s : ℝ} (hx : 0 ≤ x) (hxr : x ≤ r)
    (hxp : x ≤ p) (hps : p ≤ s) :
    x * log (r / x) ≤ x * log (s / p) + r * (p / s) - x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul, zero_add, sub_zero]
    exact mul_nonneg (hx.trans hxr) (div_nonneg (hx.trans hxp) (hx.trans (hxp.trans hps)))
  have hr := h.trans_le hxr
  have hp := h.trans_le hxp
  have hs := hp.trans_le hps
  have hl := log_le_sub_one_of_pos (show 0 < (r / x) / (s / p) from by positivity)
  rw [log_div (by positivity) (by positivity)] at hl
  have hm := mul_le_mul_of_nonneg_left hl hx
  rw [mul_sub x ((r / x) / (s / p)),
    show x * (r / x / (s / p)) = r * (p / s) from by field_simp; ring] at hm
  linarith

/-- Merging outcomes can only increase this conditional entropy sum. -/
private theorem log_sum (h : W → A) {x r : W → ℝ} (hx : ∀ w, 0 ≤ x w)
    (hr : ∀ w, x w ≤ r w) :
    ∑ w, x w * log (r w / x w) ≤ ∑ a, marginal h x a * log (marginal h r a / marginal h x a) := by
  let p := marginal h x
  let s := marginal h r
  calc
    _ ≤ ∑ w, (x w * log (s (h w) / p (h w)) + r w * (p (h w) / s (h w)) - x w) :=
      sum_le_sum fun w _ => scalar_log_bound (hx w) (hr w)
        (marginal_ge h hx w) (marginal_mono h hr (h w))
    _ = ∑ a, (p a * log (s a / p a) + s a * (p a / s a) - p a) := by
      simp only [sum_sub_distrib, sum_add_distrib]
      rw [marginal_pairing h x (fun a => log (s a / p a)),
        marginal_pairing h r (fun a => p a / s a), ← marginal_sum h x]
    _ = _ := by
      refine sum_congr rfl ?_
      intro a _
      change p a * log (s a / p a) + s a * (p a / s a) - p a = p a * log (s a / p a)
      by_cases hz : p a = 0
      · simp [hz]
      · have hs : 0 < s a :=
          (lt_of_le_of_ne (marginal_nonneg h hx a) (Ne.symm hz)).trans_le (marginal_mono h hr a)
        rw [← mul_div_assoc (s a) (p a) (s a), mul_div_cancel_left₀ _ hs.ne', add_sub_cancel_right]

def conditional (P : W → T → ℝ) (r : W → ℝ) : ℝ :=
  ∑ w, ∑ t, P w t * log (r w / P w t)

def coarsen (h : W → A) (P : W → T → ℝ) (a : A) (t : T) : ℝ :=
  marginal h (fun w => P w t) a

omit [Fintype A] in
private theorem coarse_rows (h : W → A) {P : W → T → ℝ} {r : W → ℝ}
    (hr : ∀ w, ∑ t, P w t = r w) (a : A) :
    ∑ t, coarsen h P a t = marginal h r a := by
  unfold coarsen marginal
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro w _
  by_cases he : h w = a <;> simp [he, hr]

omit [Fintype T] in
private theorem coarse_columns (h : W → A) (P : W → T → ℝ) :
    flagMass (coarsen h P) = flagMass P := by
  funext t
  exact marginal_sum h (fun w => P w t)

private theorem conditional_mono (h : W → A) {P : W → T → ℝ} {r : W → ℝ}
    (hp : ∀ w t, 0 ≤ P w t) (hr : ∀ w, ∑ t, P w t = r w) :
    conditional P r ≤ conditional (coarsen h P) (marginal h r) := by
  unfold conditional
  rw [sum_comm, sum_comm (s := (univ : Finset A))]
  refine sum_le_sum ?_
  intro t _
  apply log_sum (x := fun w => P w t) h (fun w => hp w t)
  intro w
  rw [← hr w]
  exact single_le_sum (fun u _ => hp w u) (mem_univ t)

private theorem conditional_le_entropy {P : W → T → ℝ} {r : W → ℝ}
    (hp : ∀ w t, 0 ≤ P w t) (hr : ∀ w, ∑ t, P w t = r w) (ht : ∑ w, r w = 1) :
    conditional P r ≤ entropy (flagMass P) := by
  have h := conditional_mono (fun _ : W => ()) hp hr
  simpa [conditional, entropy, coarsen, marginal, flagMass, ht, one_div, log_inv] using h

omit [Fintype A] [Fintype T] in
private theorem conditional_readout (h : W → A) (P : W → T → ℝ) (t : T) :
    marginal h (fun w => P w t / flagMass P t) =
      fun a => coarsen h P a t / flagMass P t := by
  funext a
  unfold coarsen marginal
  simp only [div_eq_mul_inv, sum_mul]
  refine sum_congr rfl ?_
  intro w _
  split <;> simp

private theorem flag_chain {P : W → T → ℝ} {r : W → ℝ}
    (hp : ∀ w t, 0 ≤ P w t) (hr : ∀ w, ∑ t, P w t = r w) :
    withFlag entropy P - entropy r = conditional P r - entropy (flagMass P) := by
  have he : entropy r = ∑ w, ∑ t, P w t * (-log (r w)) := by
    unfold entropy
    refine sum_congr rfl ?_
    intro w _
    rw [← sum_mul, hr]
  have hf : entropy (flagMass P) = ∑ w, ∑ t, P w t * (-log (flagMass P t)) := by
    unfold entropy
    rw [sum_comm (s := (univ : Finset W))]
    refine sum_congr rfl ?_
    intro t _
    rw [← sum_mul]
    rfl
  have hg : withFlag entropy P =
      ∑ w, ∑ t, flagMass P t * ((P w t / flagMass P t) * (-log (P w t / flagMass P t))) := by
    unfold withFlag entropy
    rw [sum_comm (s := (univ : Finset W))]
    simp only [mul_sum]
  rw [he, hf, hg, conditional]
  simp only [← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro w _
  refine sum_congr rfl ?_
  intro t _
  by_cases hz : P w t = 0
  · simp [hz]
  have hpos := lt_of_le_of_ne (hp w t) (Ne.symm hz)
  have hm : 0 < flagMass P t :=
    hpos.trans_le (single_le_sum (fun i _ => hp i t) (mem_univ w))
  have hr' : 0 < r w := by
    rw [← hr w]
    exact hpos.trans_le (single_le_sum (fun i _ => hp w i) (mem_univ t))
  rw [← mul_assoc, ← mul_div_assoc (flagMass P t) (P w t) (flagMass P t),
    mul_div_cancel_left₀ _ hm.ne',
    log_div hz hm.ne', log_div hr'.ne' hz]
  ring

private theorem readout_chain (h : W → A) {P : W → T → ℝ} {r : W → ℝ}
    (hp : ∀ w t, 0 ≤ P w t) (hr : ∀ w, ∑ t, P w t = r w) :
    withFlag (fun p => entropy (marginal h p)) P - entropy (marginal h r) =
    conditional (coarsen h P) (marginal h r) - entropy (flagMass P) := by
  have hc := flag_chain (P := coarsen h P)
    (fun a t => marginal_nonneg h (fun w => hp w t) a) (coarse_rows h hr)
  rw [coarse_columns] at hc
  simp only [withFlag, conditional_readout, coarse_columns] at hc ⊢
  exact hc

/-- A deterministic refinement of a readout satisfies the classical-flag
inequality for the difference of its two output entropies. -/
theorem nested_flags (a : W → A) (b : W → B) (g : B → A)
    (h : ∀ w, a w = g (b w)) : FlagDataProcessing (information a b) := by
  intro T _ P r hp hr ht
  have hleft := conditional_mono b hp hr
  have hright := conditional_le_entropy
    (P := coarsen a P) (fun y t => marginal_nonneg a (fun w => hp w t) y)
    (coarse_rows a hr) ((marginal_sum a r).trans ht)
  rw [coarse_columns] at hright
  have hmid := conditional_mono g (P := coarsen b P)
    (fun y t => marginal_nonneg b (fun w => hp w t) y) (coarse_rows b hr)
  have hcomp : coarsen g (coarsen b P) = coarsen a P := by
    funext y t
    change marginal g (marginal b (fun w => P w t)) y = marginal a (fun w => P w t) y
    rw [marginal_comp, ← funext h]
  rw [hcomp, marginal_comp, ← funext h] at hmid
  have hd : withFlag (information a b) P =
      withFlag (fun p => entropy (marginal a p)) P -
      withFlag (fun p => entropy (marginal b p)) P := by
    simp only [withFlag, information, mul_sub, sum_sub_distrib]
  rw [hd, information]
  change 0 ≤ _ ∧ _ ≤ entropy (flagMass P) - conditional P r
  have ha := readout_chain a hp hr
  have hb := readout_chain b hp hr
  constructor <;> linarith

end Classical

section Readout

variable {A : Type} [Fintype A] [DecidableEq A]

omit [Fintype A] in
private theorem marginal_fixed (k : ℕ) (h : Word n → A) :
    marginal h (fixedWeight n k) = push (shell n k) h := by
  funext a
  let r := fun w => if h w = a then (1 : ℝ) / (shell n k).card else 0
  calc
    _ = ∑ w, if w ∈ shell n k then r w else 0 := by
      refine sum_congr rfl ?_
      intro w _
      by_cases hw : w ∈ shell n k <;> simp [r, fixedWeight, hw]
    _ = ∑ w ∈ univ.filter (fun w => w ∈ shell n k), r w := (sum_filter _ _).symm
    _ = _ := by rw [filter_mem_eq_inter, univ_inter]; rfl

private theorem toggle_translate (t : Label n) (w : Word n) :
    toggle t w = toggle t 0 + w := by
  funext i
  by_cases h : i = t.1 <;> simp [toggle_eq_add, h]

private theorem shift_entropy [AddCommGroup A] (h : Word n → A)
    (hadd : ∀ x y, h (x + y) = h x + h y) (r : Word n → ℝ) (t : Label n) :
    entropy (marginal h (fun w => r (toggle t w))) = entropy (marginal h r) := by
  let v := h (toggle t 0)
  have hz : v + v = 0 := by
    unfold v
    rw [← hadd, add_self, maps_zero hadd]
  have hinv : Function.Involutive (fun a : A => v + a) := by
    intro a
    simp only [← add_assoc, hz, zero_add]
  have hm (a : A) : marginal h (fun w => r (toggle t w)) a = marginal h r (v + a) := by
    apply Fintype.sum_equiv ((toggle_involutive t).toPerm (toggle t))
    intro w
    change (if h w = a then r (toggle t w) else 0) =
      (if h (toggle t w) = v + a then r (toggle t w) else 0)
    have he : h (toggle t w) = v + h w := by rw [toggle_translate, hadd]
    simp [he]
  apply Fintype.sum_equiv (hinv.toPerm (fun a => v + a))
  intro a
  rw [hm]
  rfl

end Readout

/-- Syndrome entropy minus full coset entropy. Its change under a change of
noise law agrees with the change in the standard stabilizer expression for
coherent information because the code dimension contributes a constant. -/
def difference (c : ℕ) (f : Frame n) : (Word n → ℝ) → ℝ :=
  information (fun x => syndrome c (f.val x)) (fun x => coset c (f.val x))

theorem difference_flags (c : ℕ) (f : Frame n) : FlagDataProcessing (difference c f) := by
  apply nested_flags _ _ (fun y : Coset n c => fun i : Fin c =>
    if hi : i.val < n then y.1 ⟨i.val, hi⟩ else 0)
  intro w
  rfl

theorem difference_invariant (c : ℕ) (f : Frame n) : PauliInvariant (difference c f) := by
  intro t r _ _
  unfold difference information
  rw [shift_entropy (fun w => syndrome c (f.val w)) (fun x y => by
    simp only [f.property.1, syndrome_add]),
    shift_entropy (fun w => coset c (f.val w)) (fun x y => by simp only [f.property.1, coset_add])]

private theorem difference_formula (n : ℕ) (q : ℝ) :
    ReadoutFormula (difference (n := n) (selected n q)) (fun _ => 0)
      (firstReadout q) (secondReadout q) := by
  intro f k _
  unfold difference information
  rw [marginal_fixed, marginal_fixed, zero_add]
  rfl

/-- Change in the classical stabilizer entropy expression between independent
noise and its fixed-weight replacement. The unit is a nat. -/
def changeOfLaw (q : ℝ) (c : ℕ) (f : Frame n) : ℝ :=
  difference c f (independent n q) - difference c f (fixedWeight n ⌊n * q⌋₊)

/-- An unconditional upper bound for every pair of canonical readouts. -/
theorem change_upper {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (c : ℕ) (f : Frame n) :
    |changeOfLaw q c f| ≤ 4 * √n :=
  pauli_discrepancy_uniform hq hq' (difference_flags c f) (difference_invariant c f)

/-- An unconditional finite lower bound, including the logarithmic remainder. -/
theorem change_lower {r : ℕ} {q : ℝ} (hn : n = 17 * r) (hr : 0 < r)
    (hlo : 4 / 17 ≤ q) (hhi : q ≤ 1 / 4) :
    ∃ f : Frame n, (3 / 200 * √(n * q * (1 - q)) - 203 / 50) * log 2 - log (n + 1 : ℝ) ≤
      changeOfLaw q (selected n q) f :=
  stabilizer_witness hn hr hlo hhi (difference_flags _) (difference_formula n q)

/-- Sharp order for the explicit pair of entropies, with no information
hypotheses. All calculations are over finite probability laws. -/
theorem change_order {r : ℕ} {q : ℝ} (hn : n = 17 * r) (hlarge : 10000000000 ≤ n)
    (hlo : 4 / 17 ≤ q) (hhi : q ≤ 1 / 4) :
    ∃ f : Frame n, √n / 1000 ≤ changeOfLaw q (selected n q) f ∧
      changeOfLaw q (selected n q) f ≤ 4 * √n := by
  obtain ⟨f, hf⟩ := change_lower hn (by omega) hlo hhi
  refine ⟨f, (lower_order hlarge hlo hhi).trans hf, ?_⟩
  exact (abs_le.mp (change_upper (by linarith : 0 ≤ q) (by linarith) _ f)).2

/-- Specialization to the rational error probability in the transition test. -/
theorem target_change_order {r : ℕ} (hn : n = 17 * r) (hlarge : 10000000000 ≤ n) :
    ∃ f : Frame n, √n / 1000 ≤ changeOfLaw (4873 / 20000) (selected n (4873 / 20000)) f ∧
      changeOfLaw (4873 / 20000) (selected n (4873 / 20000)) f ≤ 4 * √n :=
  change_order hn hlarge target_interval.1 target_interval.2

end

end QubitCapacity.Symplectic
