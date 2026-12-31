import Joint

/-! Unit entries of two physical single-excitation blocks with five spectator outputs. -/
open DepolarizingCriterion
open scoped Matrix
noncomputable section
namespace QubitCapacity.Packed
open QubitCapacity.Rail
open QubitCapacity.Joint

section One
variable {α : Type} [DecidableEq α]

def hit (x : Option α) (i : α) : Bool := decide (x = some i)

theorem hit_inj : Function.Injective (@hit α _) := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some y => have := congrFun h y; simp [hit] at this
  | some x =>
    have hx := congrFun h x
    simp [hit] at hx
    exact hx.symm

lemma empty_side {a b i j : Bool} (h : damp a b i j ≠ 0) (e : a = false ∨ b = false) :
    i = a ∧ j = b := by
  cases a <;> cases b <;> cases i <;> cases j <;> simp_all [damp]

lemma diag_side {a i j : Bool} (h : damp a a i j ≠ 0) : i = j := by
  cases a <;> cases i <;> cases j <;> simp_all [damp]

lemma correct (a b : Bool) : damp a b a b = (if a then s else 1) * (if b then s else 1) := by
  cases a <;> cases b <;> simp [damp,s_sq]

lemma vacuum_entry (a : Bool) : damp a a false false = if a then 1/2 else 1 := by
  cases a <;> simp [damp]

def er (a b : α) (x y : Option α) : ℝ :=
  ((if x = some a ∧ y = some b then 1 else 0) +
   (if a = b ∧ x = none ∧ y = none then 1 else 0)) / 2

theorem rail_prod [Fintype α] (a b : α) (x y : Option α) :
    (∏ i, damp (hit (some a) i) (hit (some b) i) (hit x i) (hit y i)) = er a b x y := by
  by_cases yes : x = some a ∧ y = some b
  · rcases yes with ⟨rfl,rfl⟩
    simp_rw [correct, Finset.prod_mul_distrib]
    simp [hit, er, s_sq]
  by_cases lost : a = b ∧ x = none ∧ y = none
  · rcases lost with ⟨rfl,rfl,rfl⟩
    simp [hit, er, vacuum_entry]
  rw [er, ite_eq_right yes, ite_eq_right lost, add_zero, zero_div]
  by_contra hn
  have ok (i : α) :
      damp (hit (some a) i) (hit (some b) i) (hit x i) (hit y i) ≠ 0 := by
    intro zero
    exact hn (Finset.prod_eq_zero (Finset.mem_univ i) zero)
  by_cases same : a = b
  · subst b
    have eq : x = y := hit_inj (funext fun i => diag_side (ok i))
    subst y
    cases x with
    | none => exact lost ⟨rfl,rfl,rfl⟩
    | some c =>
      have ne : a ≠ c := by
        intro he
        subst c
        exact yes ⟨rfl,rfl⟩
      have hc := (empty_side (ok c) (Or.inl (by simp [hit,ne]))).1
      simp [hit,ne] at hc
  · have e (i : α) :
        hit (some a) i = false ∨ hit (some b) i = false := by
      by_cases hi : a = i
      · subst i; exact Or.inr (by simp [hit, Ne.symm same])
      · exact Or.inl (by simp [hit, hi])
    apply yes
    exact ⟨hit_inj (funext fun i => (empty_side (ok i) (e i)).1),
      hit_inj (funext fun i => (empty_side (ok i) (e i)).2)⟩
end One

abbrev Index := Bool ⊕ (Bool × Bool)
abbrev Spec := Bool × (Bool × Bool → Bool)
abbrev Out := Bool × Option Bool × Option (Bool × Bool)
abbrev In := Bool × Bool × Bool × Bool

def sites : Index ≃ Fin 6 := Fintype.equivFinOfCardEq (by decide)

def letters (z : Spec × Out) : Index → Fin (2*2)
  | .inl i => wire (if i then z.1.1 else z.2.1, hit z.2.2.1 i)
  | .inr i => wire (z.1.2 i, hit z.2.2.2 i)

def lab (z : Spec × Out) : Fin ((2*2)^6) :=
  (finPowEquiv (2*2) 6).symm (fun i => letters z (sites.symm i))

theorem letters_injective : Function.Injective letters := by
  rintro ⟨⟨m,s₁⟩,⟨i,f,g⟩⟩ ⟨⟨n,s₂⟩,⟨j,k,l⟩⟩ h
  have hb (x : Bool) : (if x then m else i, hit f x) = (if x then n else j, hit k x) :=
    wire.injective (congrFun h (.inl x))
  have hp (x : Bool × Bool) : (s₁ x, hit g x) = (s₂ x, hit l x) :=
    wire.injective (congrFun h (.inr x))
  have hm : m = n := congrArg Prod.fst (hb true)
  have hi : i = j := congrArg Prod.fst (hb false)
  have he : s₁ = s₂ := funext fun x => congrArg Prod.fst (hp x)
  have hf : f = k := hit_inj (funext fun x => congrArg Prod.snd (hb x))
  have hg : g = l := hit_inj (funext fun x => congrArg Prod.snd (hp x))
  rw [hm, hi, he, hf, hg]

theorem lab_injective : Function.Injective lab := by
  intro a b h
  have hh := (finPowEquiv (2*2) 6).symm.injective h
  apply letters_injective
  funext i
  simpa using congrFun hh (sites i)

def wireIn (a : In) := lab ((false,fun _ => false), a.1, some a.2.1, some a.2.2)

def weight (q : ℝ) (z : Spec) : ℝ :=
  spectator q z.1 * ∏ x, spectator q (z.2 x)

theorem sum_weights (q : ℝ) : ∑ z : Spec, (weight q z : ℂ) = 1 := by
  have h : ∑ b : Bool, spectator q b = 1 := by
    simp [spectator,p,r]
  have hprod : (∑ f : Bool × Bool → Bool, ∏ x, spectator q (f x)) = 1 := by
    rw [← Fintype.prod_sum (fun _ : Bool × Bool => spectator q)]
    simp only [h, Finset.prod_const_one]
  have real : ∑ z : Spec, weight q z = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [weight, ← Finset.mul_sum, hprod, mul_one, h]
  rw [← Complex.ofReal_sum, real, Complex.ofReal_one]

lemma spectator_entry (q : ℝ) (i : Bool) :
    dep q false false i i = spectator q i := by
  cases i <;> simp [dep, spectator, t,p,r]
  ring

def eff (q : ℝ) (a b : In) (i j : Out) :=
  dep q a.1 b.1 i.1 j.1 * er a.2.1 b.2.1 i.2.1 j.2.1 * er a.2.2 b.2.2 i.2.2 j.2.2

lemma first (q : ℝ) (a b i j : Bool) (z : Bool) :
    (∏ k : Bool, dep q (if k then false else a) (if k then false else b)
      (if k then z else i) (if k then z else j)) =
      spectator q z * dep q a b i j := by
  simp [spectator_entry, mul_comm]

set_option maxHeartbeats 600000 in
theorem physical (q : ℝ) (h0 : 0 ≤ t q) (h1 : t q ≤ 1)
    (a b : In) (z : Spec) (i j : Out) :
    unitEntry ((paired q h0 h1).tensorPow 6) (wireIn a) (wireIn b) (lab (z,i)) (lab (z,j)) =
      (weight q z : ℂ) * (eff q a b i j : ℂ) := by
  rw [unitEntry_tensorPow_word, ← Equiv.prod_comp sites]
  simp only [wireIn, lab, Equiv.apply_symm_apply, Equiv.symm_apply_apply,
    Fintype.prod_sum_type, letters, paired_on_units, pair,
    Finset.prod_mul_distrib, ← Complex.ofReal_prod, rail_prod, spectator_entry, first]
  simp only [weight, eff, Complex.ofReal_mul]
  ring

end QubitCapacity.Packed
