import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Deterministic algebraic steps in the redundant selector.
These results do not formalize the entropy estimate, existence of infinite
volume limits, their stationarity, or their uniqueness.
-/
namespace Selector

/-- If precisely two memberships are forbidden, nonempty A and B force
three translates of one subgroup, including in the singleton case. -/
theorem sumCosets (A B C : ℤ → Prop) (a b : ℤ)
    (ha : A a) (hb : B b)
    (ab : ∀ x y, A x → B y → C (x+y))
    (ac : ∀ x y, A x → C (x+y) → B y)
    (bc : ∀ x y, B y → C (x+y) → A x) :
    ∃ H : AddSubgroup ℤ,
      (∀ t, A (a+t) ↔ t ∈ H) ∧
      (∀ t, B (b+t) ↔ t ∈ H) ∧
      (∀ t, C (a+b+t) ↔ t ∈ H) := by
  have hA (t : ℤ) : A (a+t) ↔ C (a+b+t) := by
    rw [show a+b+t = (a+t)+b by ring]
    exact ⟨fun ht => ab _ _ ht hb, fun ht => bc _ _ hb ht⟩
  have hB (t : ℤ) : B (b+t) ↔ C (a+b+t) := by
    rw [add_assoc]
    exact ⟨fun ht => ab _ _ ha ht, fun ht => ac _ _ ha ht⟩
  have h0 : C (a+b) := ab _ _ ha hb
  let H : AddSubgroup ℤ := {
    carrier := {t | C (a+b+t)}
    zero_mem' := by change C (a+b+0); simpa using h0
    add_mem' := by
      intro t u ht hu
      change C (a+b+(t+u))
      rw [show a+b+(t+u) = a+t+(b+u) by ring]
      exact ab _ _ ((hA t).mpr ht) ((hB u).mpr hu)
    neg_mem' := by
      intro t ht
      change C (a+b+ -t)
      apply (hB (-t)).mp
      apply ac (a+t) _ ((hA t).mpr ht)
      rw [show a+t+(b+ -t) = a+b by ring]
      exact h0
  }
  exact ⟨H,hA,hB,fun _ => Iff.rfl⟩

/-- Two dominating coordinates force a period of the first word. -/
theorem repeatedShift {α : Type*} (f g : ℤ → α) (j k : ℤ)
    (a : ∀ i, g (i+2*j) = f i) (b : ∀ i, g (i+2*k) = f i) :
    ∀ i, f (i+2*(k-j)) = f i := by
  intro i
  rw [← a, show i+2*(k-j)+2*j = i+2*k by ring, b]

/-- The four even probes at a coordinate together with the last local
test forbid a dominating coordinate if the least positive period is 4r.
It suffices that 4r is a period and that 2r is not. -/
theorem quarterPeriod {α : Type*} (f u v w h y : ℤ → α) (j r : ℤ)
    (period : ∀ i, f (i+4*r) = f i)
    (half : ∃ i, f i ≠ f (i+2*r))
    (u0 : ∀ i, u (i+2*j) = f i) (v0 : ∀ i, v (i+4*j) = f i)
    (w0 : ∀ i, w (i+8*j) = f i) (h0 : ∀ i, h (i+12*j) = f i)
    (test : ∀ i k, v (i+4*k) = f i → w (i+8*k) = f i → h (i+12*k) = f i →
                      f i ≠ u (i+2*k) → f i = y k) : False := by
  have aux (i : ℤ) (ne : f i ≠ f (i+2*r)) : f i = y (j+r) := by
    apply test
    · rw [show i+4*(j+r) = (i+4*r)+4*j by ring, v0, period]
    · rw [show i+8*(j+r) = (i+4*r+4*r)+8*j by ring, w0, period, period]
    · rw [show i+12*(j+r) = (i+4*r+4*r+4*r)+12*j by ring,
          h0, period, period, period]
    · rw [show i+2*(j+r) = (i+2*r)+2*j by ring, u0]
      exact ne
  obtain ⟨i, hi⟩ := half
  have hi' : f (i+2*r) ≠ f (i+2*r+2*r) := by
    rw [show i+2*r+2*r = i+4*r by ring, period]
    exact Ne.symm hi
  exact hi ((aux i hi).trans (aux (i+2*r) hi').symm)

/-- The register of three-site windows is disjoint if all their old
triples are regular. This is the local combinatorial implication. -/
theorem noOverlap (a b c : ℤ) (regular : a+b+c=1)
    (ha : a=1) (hb : b=1) (hc : 0 ≤ c) : False := by
  linarith

#print axioms sumCosets
#print axioms repeatedShift
#print axioms quarterPeriod
#print axioms noOverlap
end Selector
