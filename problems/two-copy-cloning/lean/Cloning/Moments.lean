import Cloning.Cubic

/-!
# Cancelling finitely many orders by direct sums

Each atom represents a positive scale and two counts of ordinary and
interchanged summands. The power sums are unnormalized. The dimension
estimate, the operator representation and the construction of the
seven input arrays are external.
-/

namespace Cloning.Moments

structure Atom where
  t : ℕ
  a : ℕ
  b : ℕ

def mass (c : Atom → ℕ) (k : ℕ) (x : List Atom) : ℕ :=
  (x.map fun z => c z * z.t ^ k).sum

abbrev plus (k : ℕ) (x : List Atom) := mass Atom.a k x
abbrev minus (k : ℕ) (x : List Atom) := mass Atom.b k x

def up (q : ℕ) (z : Atom) : Atom := ⟨q * z.t, z.a, z.b⟩
def copies (m : ℕ) (z : Atom) : Atom := ⟨z.t, m * z.a, m * z.b⟩
def flip (z : Atom) : Atom := ⟨z.t, z.b, z.a⟩

def step (q k r : ℕ) (x : List Atom) : List Atom :=
  let y := x.map (up q)
  let z := x.map (copies (q^k))
  if k < r then y ++ z.map flip else z ++ y.map flip

def build (q r : ℕ) : List ℕ → List Atom
  | [] => [⟨1, 1, 0⟩]
  | k :: t => step q k r (build q r t)

theorem massAppend (c : Atom → ℕ) (k : ℕ) (x y : List Atom) :
    mass c k (x ++ y) = mass c k x + mass c k y := by
  simp [mass]

theorem stepSums (q k r j : ℕ) (x : List Atom) :
    let a := if k < r then q^j else q^k
    let b := if k < r then q^k else q^j
    plus j (step q k r x) = a * plus j x + b * minus j x ∧
    minus j (step q k r x) = a * minus j x + b * plus j x := by
  have h (f : Atom → Atom) (c d : Atom → ℕ) (y : List Atom) (z : ℕ)
      (hf : ∀ e, c (f e) * (f e).t ^ j = z * (d e * e.t ^ j)) :
      mass c j (y.map f) = z * mass d j y := by
    induction y with
    | nil => simp [mass]
    | cons e y ih =>
      simp only [List.map_cons, mass, List.sum_cons, Nat.mul_add] at ih ⊢
      rw [hf, ih]
  have u1 := h (up q) Atom.a Atom.a x (q^j) (by intro e; simp [up, mul_pow]; ring)
  have u2 := h (up q) Atom.b Atom.b x (q^j) (by intro e; simp [up, mul_pow]; ring)
  have c1 := h (copies (q^k)) Atom.a Atom.a x (q^k) (by intro e; simp [copies, mul_assoc])
  have c2 := h (copies (q^k)) Atom.b Atom.b x (q^k) (by intro e; simp [copies, mul_assoc])
  have f1 (y : List Atom) : mass Atom.a j (y.map flip) = mass Atom.b j y := by
    simpa only [one_mul] using h flip Atom.a Atom.b y 1 (by intro e; simp [flip])
  have f2 (y : List Atom) : mass Atom.b j (y.map flip) = mass Atom.a j y := by
    simpa only [one_mul] using h flip Atom.b Atom.a y 1 (by intro e; simp [flip])
  by_cases hk : k < r <;>
    simp only [step, plus, minus, hk, ↓reduceIte, massAppend, f1, f2, u1, u2, c1, c2,
      and_self]

theorem cancel (q r : ℕ) (ks : List ℕ) (k : ℕ) (hk : k ∈ ks) :
    plus k (build q r ks) = minus k (build q r ks) := by
  induction ks with
  | nil => simp at hk
  | cons j js ih =>
    rw [build]
    obtain ⟨ha,hb⟩ := stepSums q j r k (build q r js)
    rw [ha, hb]
    rcases List.mem_cons.mp hk with he | ht
    · subst j
      simp only [ite_self]
      exact add_comm _ _
    · rw [ih ht]

theorem positiveScales {q : ℕ} (hq : 0 < q) (r : ℕ) (ks : List ℕ) :
    ∀ z ∈ build q r ks, 0 < z.t := by
  induction ks with
  | nil => simp [build]
  | cons k ks ih =>
    simp only [build, step]
    split <;> simp only [List.forall_mem_append, List.forall_mem_map, flip, up, copies] <;>
      constructor <;> intro z hz <;> first | exact ih z hz | exact Nat.mul_pos hq (ih z hz)

theorem oneStep {q a b p n l : ℕ}
    (h : q * n ≤ l * (p+n)) (hb : q * b ≤ a) :
    q * (a*n+b*p) ≤ (l+1) * ((a*p+b*n)+(a*n+b*p)) := by
  nlinarith only [Nat.mul_le_mul_left a h, Nat.mul_le_mul_right p hb,
    Nat.zero_le (l*b*(p+n)), Nat.zero_le (b*(p+n)), Nat.zero_le (a*n)]

theorem massBound {q : ℕ} (hq : 0 < q) (r : ℕ) (ks : List ℕ) (hr : r ∉ ks) :
    let p := plus r (build q r ks)
    let n := minus r (build q r ks)
    0 < p ∧ q * n ≤ ks.length * (p+n) := by
  induction ks with
  | nil => simp [build, plus, minus, mass]
  | cons k ks ih =>
    have hh : r ∉ ks := fun h => hr (List.mem_cons.mpr (.inr h))
    have ne : r ≠ k := fun e => hr (List.mem_cons.mpr (.inl e))
    obtain ⟨hp,hi⟩ := ih hh
    obtain ⟨ha,hb⟩ := stepSums q k r r (build q r ks)
    simp only [build, ha, hb, List.length_cons]
    constructor
    · apply Nat.add_pos_left
      apply Nat.mul_pos _ hp
      split <;> positivity
    · apply oneStep hi
      split
      · rename_i hk
        rw [← pow_succ']
        exact Nat.pow_le_pow_right hq hk
      · rename_i hk
        rw [← pow_succ']
        exact Nat.pow_le_pow_right hq (by omega)

def levels (r m : ℕ) := (List.range (m+1)).filter (fun i => i != r)

theorem scalesExist (r m : ℕ) :
    ∃ x : List Atom, (∀ z ∈ x, 0 < z.t) ∧
      (∀ k ≤ m, k ≠ r → plus k x = minus k x) ∧
      0 < plus r x ∧ 10000000 * minus r x ≤ plus r x + minus r x := by
  let ks := levels r m
  let q := 10000000 * (ks.length + 1)
  have hq : 0 < q := by unfold q; positivity
  refine ⟨build q r ks, positiveScales hq r ks, ?_, ?_⟩
  · intro k hk hn
    apply cancel
    simp [ks, levels, hn, Nat.lt_succ_of_le hk]
  · obtain ⟨hp,hs⟩ := massBound hq r ks (by simp [ks, levels])
    refine ⟨hp, ?_⟩
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos ks.length)
    calc
      _ = q * minus r (build q r ks) := by unfold q; rw [Nat.succ_eq_add_one]; ring
      _ ≤ _ := hs
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)

theorem gain {a b : ℝ} (ha : 95598 / 1000000000 ≤ a) (hb : -4 ≤ b)
    {p n : ℕ} (hp : 0 < p) (hn : 10000000 * n ≤ p+n) :
    95 / 1000000 < (p*a + n*b) / (p+n : ℝ) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hn' : 10000000 * (n:ℝ) ≤ p+n := by exact_mod_cast hn
  rw [lt_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left ha hp'.le,
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n), hn', hp']

theorem sameData {p n : ℕ} (u v : ℝ) (h : p = n ∨ u = v) :
    (p:ℝ) * u + n * v = p * v + n * u := by
  rcases h with e | e
  · rw [e, add_comm]
  · rw [e]

theorem matchedOrders (m : ℕ) :
    ∃ x : List Atom, (∀ z ∈ x, 0 < z.t) ∧
      (∀ (f g : ℕ → ℝ), f 4 = g 4 → ∀ k ≤ m,
        (plus k x : ℝ)*f k + minus k x*g k =
        (plus k x : ℝ)*g k + minus k x*f k) ∧
      ∀ a b : ℝ, 95598 / 1000000000 ≤ a → -4 ≤ b →
        95 / 1000000 < (plus 4 x*a + minus 4 x*b) / (plus 4 x + minus 4 x : ℝ) := by
  obtain ⟨x,hx,h,hp,hn⟩ := scalesExist 4 m
  refine ⟨x,hx,?_,fun a b ha hb => gain ha hb hp hn⟩
  intro f g he k hk
  apply sameData
  by_cases eq : k = 4
  · right; rw [eq,he]
  · exact .inl (h k hk eq)

end Cloning.Moments
