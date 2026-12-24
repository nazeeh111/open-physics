import MQSP.Greedy

/-! An independent first-entry obstruction and the exact example from
Németh et al., equation (11). Apply the corner test to the
actual Laurent coefficients. -/
noncomputable section
namespace MQSP
open ComplexConjugate
open scoped Classical

variable {m n : ℕ} {P Q : Laurent m} {r : Row m} {v w x y : Lattice m} {z : ℂ}

/-- At a corner of the smallest symmetric box all coordinate bounds are met. -/
def corner (P : Laurent m) (w : Lattice m) : Prop :=
  ∀ j, widthAt P j ≤ (w j).natAbs

/-- Conjugation up to one common multiplier and a choice of sign. -/
def linePair (a x : ℂ) : Prop := conj x = a*x ∨ conj x = -(a*x)

theorem linePair.zero (a : ℂ) : linePair a 0 := by simp [linePair]

theorem linePair.mul {a b x y : ℂ} (hx : linePair a x) (hy : linePair b y) :
    linePair (a*b) (x*y) := by
  unfold linePair
  rw [map_mul]
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> rw [hx,hy]
  · left; ring
  · right; ring
  · right; ring
  · left; ring

theorem linePair.compare {a x y : ℂ} (hx : linePair a x) (hy : linePair a y) :
    conj x * y = x * conj y ∨ conj x * y = -(x * conj y) := by
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> rw [hx,hy]
  · left; ring
  · right; ring
  · right; ring
  · left; ring

theorem linePair.next {a x : ℂ} (h : linePair a x) (hz : unitPhase z) :
    linePair ((conj z)^2*a) (z*x) ∧
    linePair a (z*x+conj z*x) ∧ linePair a (z*x-conj z*x) := by
  have hr : linePair ((conj z)^2) z := by
    left
    have he := phase_sq hz.bar
    rw [starRingEnd_apply,starRingEnd_apply,star_star] at he
    exact he.symm
  have hp : linePair 1 (z+conj z) := by
    left
    rw [map_add,one_mul,starRingEnd_apply,starRingEnd_apply,star_star,add_comm]
  have hn : linePair 1 (z-conj z) := by
    right
    rw [map_sub,one_mul,starRingEnd_apply,starRingEnd_apply,star_star,neg_sub]
  rw [← add_mul, ← sub_mul]
  exact ⟨hr.mul h,by simpa only [one_mul] using hp.mul h,by simpa only [one_mul] using hn.mul h⟩

theorem linePair.half {a x : ℂ} (h : linePair a x) : linePair a ((1/2)*x) := by
  have hh : linePair 1 (1/2) := by left; simp [map_ofNat]
  simpa only [one_mul] using hh.mul h

def marked (r : Row m) (s a : ℂ) : Prop :=
  ∀ k, corner r.1 k → linePair s (r.1 k) ∧ linePair a (r.1 k+r.2 k) ∧ linePair a (r.1 k-r.2 k)

theorem Grouped.absent (g : Grouped r) (j : Fin m)
    (h : widthAt r.1 j < (w j).natAbs) : r.1 w = 0 ∧ r.2 w = 0 := by
  have hw : Word (total r.1) r.1 r.2 := g.minimum
  apply hw.symmetries.2
  intro hf
  exact (Nat.not_le_of_gt h) (hf j).1

theorem Grouped.corner_step {s a : ℂ} (g : Grouped r) (hr : exposed r)
    (hv : v ≠ 0) (hz : unitPhase z) (hm : marked r s a) :
    marked (turn z (push v r)) ((conj z)^2*a) a := by
  intro k hk
  have ge (j : Fin m) : widthAt r.1 j + (v j).natAbs ≤ (k j).natAbs := by
    simpa only [hr.degree g.mirror hv hz] using hk j
  have ha : corner r.1 (k-v) := by
    intro i
    rw [Pi.sub_apply]
    have := ge i
    omega
  have hb : corner r.1 (k- -v) := by
    intro i
    rw [Pi.sub_apply, Pi.neg_apply]
    have := ge i
    omega
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  change v j ≠ 0 at hj
  have disjoint : widthAt r.1 j < ((k-v) j).natAbs ∨
      widthAt r.1 j < ((k- -v) j).natAbs := by
    simp only [Pi.sub_apply,Pi.neg_apply]
    have := ge j
    omega
  have h := push_at r v k
  simp only [Prod.mk.injEq] at h
  simp only [turn,scalar_eval,h.1,h.2]
  rcases disjoint with e|e
  · obtain ⟨l,f⟩ := g.absent j e
    obtain ⟨h₁,h₂,h₃⟩ := (hm _ hb).2.2.half.next hz
    simp only [l,f,add_zero,zero_add,zero_sub,mul_neg,← sub_eq_add_neg,sub_neg_eq_add]
    simp only [sub_neg_eq_add] at h₁ h₂ h₃
    exact ⟨h₁,h₃,h₂⟩
  · obtain ⟨l,f⟩ := g.absent j e
    simp only [l,f,sub_zero,add_zero]
    exact (hm _ ha).2.1.half.next hz

theorem Grouped.corners (g : Grouped r) : ∃ s a, marked r s a := by
  induction g with
  | start z hz =>
    refine ⟨(conj z)^2,(conj z)^2,?_⟩
    intro k _
    have he : linePair ((conj z)^2) ((scalar z : Laurent m) k) := by
      by_cases e : (0 : Lattice m) = k
      · subst k
        simp only [scalar,AddMonoidAlgebra.single_apply,if_true]
        have hf := phase_sq hz.bar
        rw [starRingEnd_apply,starRingEnd_apply,star_star] at hf
        exact .inl hf.symm
      · simpa only [scalar,AddMonoidAlgebra.single_apply,if_neg e] using
          linePair.zero ((conj z)^2)
    simpa using And.intro he (And.intro he he)
  | last h hr hv hz ih =>
    obtain ⟨s,a,ha⟩ := ih
    exact ⟨_,_,h.corner_step hr hv hz ha⟩

/-- A P-only obstruction valid at every length and after adding idle variables. -/
theorem Word.corner_test (h : Word n P Q) (ha : corner P x) (hb : corner P y) (t : ℂ) :
    conj (t * P x) * (t * P y) = (t * P x) * conj (t * P y) ∨
    conj (t * P x) * (t * P y) = -((t * P x) * conj (t * P y)) := by
  obtain ⟨s,a,hc⟩ := h.grouped.corners
  have ht : linePair (conj t/t) t := by
    by_cases h0 : t = 0
    · rw [h0]
      exact linePair.zero _
    · exact Or.inl (div_mul_cancel₀ _ h0).symm
  exact (ht.mul (hc _ ha).1).compare (ht.mul (hc _ hb).1)

/-- Eq. (11) in Németh et al. uses two such corners, with a common
scaling t = 25 sqrt(37*493). All remaining coefficients are arbitrary. -/
theorem nemeth_corners (j₀ : Fin m) (n : ℕ) (P : Laurent m) (x y : Lattice m) (t : ℂ)
    (ha : corner P x) (hb : corner P y)
    (hx : t * P x = 222) (hy : t * P y = 684 + 336 * Complex.I) :
    synthesize j₀ n P = ∅ := by
  by_contra h
  obtain ⟨Q,hQ⟩ := (synthesize_iff j₀ n P).mp (Finset.nonempty_iff_ne_empty.mpr h)
  have e := hQ.corner_test ha hb t
  rw [hx,hy] at e
  rcases e with he | he
  · have hi := congrArg Complex.im he
    norm_num [Complex.mul_im,Complex.mul_re,Complex.add_im,Complex.add_re] at hi
  · have hr := congrArg Complex.re he
    norm_num [Complex.mul_im,Complex.mul_re,Complex.add_im,Complex.add_re] at hr

/-- Equation (11) after collecting coefficients as in the paper, with a
common divisor t. Only the two indicated coefficients and the box are used. -/
def lattice2 (a b : ℤ) : Lattice 2 := fun j => if j = 0 then a else b

def nemethP (t : ℂ) : Laurent 2 :=
  AddMonoidAlgebra.single (lattice2 (-2) (-2)) (222/t) +
  AddMonoidAlgebra.single (lattice2 (-2) 0) ((724 - 496*Complex.I)/t) +
  AddMonoidAlgebra.single (lattice2 (-2) 2) ((684 + 336*Complex.I)/t) +
  AddMonoidAlgebra.single (lattice2 0 (-2)) ((-732 - 48*Complex.I)/t) +
  AddMonoidAlgebra.single (lattice2 0 0) ((1384 - 719*Complex.I)/t) +
  AddMonoidAlgebra.single (lattice2 0 2) ((-732 - 48*Complex.I)/t) +
  AddMonoidAlgebra.single (lattice2 2 (-2)) ((684 + 336*Complex.I)/t) +
  AddMonoidAlgebra.single (lattice2 2 0) ((724 - 496*Complex.I)/t) +
  AddMonoidAlgebra.single (lattice2 2 2) (222/t)

theorem lattice2_eq {x y a b : ℤ} :
    lattice2 x y = lattice2 a b ↔ x = a ∧ y = b := by
  constructor
  · intro e
    exact ⟨by simpa [lattice2] using congrFun e 0, by simpa [lattice2] using congrFun e 1⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem nemeth_box (t : ℂ) (j : Fin 2) : widthAt (nemethP t) j ≤ 2 := by
  apply Finset.sup_le
  intro k hk
  by_contra hn
  have ne (a b : ℤ) (h : a.natAbs ≤ 2) (g : b.natAbs ≤ 2) : lattice2 a b ≠ k := by
    rintro rfl
    apply hn
    unfold lattice2
    split <;> assumption
  have h : nemethP t k ≠ 0 := Finsupp.mem_support_iff.mp hk
  apply h
  simp only [nemethP,add_eval,AddMonoidAlgebra.single_apply]
  simp (disch := decide) only [ne, if_false, add_zero]

theorem nemeth_impossible (n : ℕ) (t : ℂ) (ht : t ≠ 0) :
    ¬ ∃ a : Angles 2, a.word.steps = n ∧ a.word.matrix 0 0 = nemethP t := by
  have h := nemeth_corners (0 : Fin 2) n (nemethP t) (lattice2 2 2) (lattice2 2 (-2)) t
  have hf : synthesize (0 : Fin 2) n (nemethP t) = ∅ := by
    apply h
    · intro i
      simpa [lattice2] using nemeth_box t i
    · intro i
      have he : ((lattice2 2 (-2)) i).natAbs = 2 := by unfold lattice2; split <;> decide
      rw [he]
      exact nemeth_box t i
    · refine Eq.trans (congrArg (t * ·) ?_) (mul_div_cancel₀ _ ht)
      norm_num [nemethP,add_eval, AddMonoidAlgebra.single_apply,lattice2_eq]
    · refine Eq.trans (congrArg (t * ·) ?_) (mul_div_cancel₀ _ ht)
      norm_num [nemethP,add_eval, AddMonoidAlgebra.single_apply,lattice2_eq]
  rw [← greedy_synthesis (m := 2) (by decide)]
  exact fun h' => h'.ne_empty hf

theorem nemeth_all_lengths (n : ℕ) :
    ¬ ∃ a : Angles 2, a.word.steps = n ∧ a.word.matrix 0 0 =
      nemethP (25 * (Real.sqrt (37*493) : ℂ)) := by
  apply nemeth_impossible
  have hp : 0 < Real.sqrt (37*493) := Real.sqrt_pos.2 (by norm_num)
  exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hp.ne')

end MQSP
