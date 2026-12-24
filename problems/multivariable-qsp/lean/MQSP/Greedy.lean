import MQSP.Angles

/-!
The constructive last-signal rule, the sharp length and one-factorization synthesis.
Inspect two extremal coefficients of each upper face. They survive addition of
a nonzero signed block even if the interior coefficients cancel.
-/
noncomputable section
namespace MQSP
open ComplexConjugate
open scoped Classical

variable {m n : ℕ} {P Q : Laurent m} {r : Row m} {v w : Lattice m} {z u : ℂ}

/-- Maximum absolute exponent in one variable, with zero assigned to the empty support. -/
def widthAt (P : Laurent m) (j : Fin m) : ℕ :=
  P.support.sup fun k => (k j).natAbs

def total (P : Laurent m) : ℕ := ∑ j, widthAt P j

def cost (v : Lattice m) : ℕ := ∑ j, (v j).natAbs

/-- Maximize coordinate j, then take either lexicographic end of the face. -/
def below (j : Fin m) (b : Bool) (x y : Lattice m) : Prop :=
  x j < y j ∨ (x j = y j ∧
    if b then toLex x < toLex y else toLex y < toLex x)

variable {j : Fin m} {b : Bool} {x y t : Lattice m}

theorem below.trans (h : below j b x y) (g : below j b y t) : below j b x t := by
  rcases h with h | ⟨a,h⟩ <;> rcases g with g | ⟨c,g⟩
  · exact Or.inl (lt_trans h g)
  · exact Or.inl (h.trans_eq c)
  · exact Or.inl (a.trans_lt g)
  · refine Or.inr ⟨a.trans c, ?_⟩
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at *
    · exact lt_trans g h
    · exact lt_trans h g

theorem below.add (h : below j b x y) (a : Lattice m) : below j b (a+x) (a+y) := by
  rcases h with h | ⟨e,h⟩
  · exact Or.inl (add_lt_add_left h (a j))
  · refine Or.inr ⟨congrArg (a j + ·) e, ?_⟩
    cases b <;> simp only [toLex_add, Bool.false_eq_true, if_false, if_true] at * <;>
      exact add_lt_add_left h _

theorem below.shift (h : below j b (x+v) y) : below j b x (y-v) := by
  have h' := h.add (-v)
  rwa [show -v+(x+v) = x by abel, show -v+y = y-v by abel] at h'

theorem below.ne (h : below j b x y) : x ≠ y := by
  rintro rfl
  cases b <;> simp [below] at h

theorem signed_order (hv : v ≠ 0) :
    toLex v < toLex (-v) ∨ toLex (-v) < toLex v := by
  apply lt_or_gt_of_ne
  intro e
  apply hv
  funext i
  have h := congrFun (toLex.injective e) i
  simp only [Pi.neg_apply] at h
  change v i = 0
  omega

def topBound (r : Row m) (j : Fin m) (b : Bool) (w : Lattice m) : Prop :=
  ∀ k, below j b w k → r.1 k = 0 ∧ r.2 k = 0

def exposed (r : Row m) : Prop :=
  ∀ j b, ∃ w, topBound r j b w ∧ w j = (widthAt r.1 j : ℤ) ∧
    r.1 w + r.2 w ≠ 0 ∧ r.1 w - r.2 w ≠ 0

theorem expose_start (hz : unitPhase z) : exposed ((scalar z, 0) : Row m) := by
  intro j b
  have he : widthAt (scalar z) j = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro k hk
    have hn := Finsupp.mem_support_iff.mp hk
    have hk0 : (0 : Lattice m) = k := by
      by_contra h
      simp [scalar, AddMonoidAlgebra.single_apply, h] at hn
    subst k
    simp
  refine ⟨0, ?_, by simp [he], ?_, ?_⟩
  · intro k hk
    simp [scalar, AddMonoidAlgebra.single_apply, hk.ne]
  · simpa [scalar, AddMonoidAlgebra.single_apply] using hz.ne_zero
  · simpa [scalar, AddMonoidAlgebra.single_apply] using hz.ne_zero

def front (r : Row m) (j : Fin m) (b : Bool) (d : ℕ) (plus : Bool) : Prop :=
  ∃ w, topBound r j b w ∧ w j = (d : ℤ) ∧ r.1 w ≠ 0 ∧
    r.2 w = if plus then r.1 w else -r.1 w

theorem exposed.forward (hr : exposed r) (h : below j b (-v) v) :
    front (push v r) j b (widthAt r.1 j + (v j).natAbs) true := by
  obtain ⟨w,hw,he,ha,_⟩ := hr j b
  have ht := h.add w
  have low := hw (w+v- -v) ht.shift
  have eq := push_at r v (w+v)
  simp only [add_sub_cancel_right, low.1, low.2, sub_zero, add_zero, Prod.mk.injEq] at eq
  refine ⟨w+v, ?_, ?_, eq.1.symm ▸ mul_ne_zero (by norm_num) ha, eq.2.trans eq.1.symm⟩
  · intro k hk
    exact push_at_zero _ _ _ (hw _ hk.shift) (hw _ (ht.trans hk).shift)
  · have hn : 0 ≤ v j := by
      rcases h with h | ⟨h,_⟩ <;> simp only [Pi.neg_apply] at h <;> omega
    rw [Pi.add_apply, he, Nat.cast_add, Int.natAbs_of_nonneg hn]

theorem exposed.backward (hr : exposed r) (h : below j b v (-v)) :
    front (push v r) j b (widthAt r.1 j + (v j).natAbs) false := by
  obtain ⟨w,hw,he,_,hd⟩ := hr j b
  have ht := h.add w
  have low := hw (w+ -v-v) ht.shift
  have eq := push_at r v (w+ -v)
  simp only [add_sub_cancel_right, low.1, low.2, add_zero, zero_add, zero_sub, Prod.mk.injEq] at eq
  refine ⟨w+ -v, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact push_at_zero _ _ _ (hw _ (ht.trans hk).shift) (hw _ hk.shift)
  · have hn : 0 ≤ -(v j) := by
      rcases h with h | ⟨h,_⟩ <;> simp only [Pi.neg_apply] at h <;> omega
    rw [Pi.add_apply, Pi.neg_apply, he, Nat.cast_add, ← Int.natAbs_neg (v j),
      Int.natAbs_of_nonneg hn]
  · rw [eq.1]
    exact mul_ne_zero (by norm_num) hd
  · rw [eq.1, eq.2, mul_neg]
    rfl

def mirrors (r : Row m) : Prop :=
  ∀ k, r.1 (-k) = r.1 k ∧ r.2 (-k) = -r.2 k

theorem mirrors.start (z : ℂ) : mirrors ((scalar z,0) : Row m) := by
  intro k
  simp [scalar, AddMonoidAlgebra.single_apply, eq_comm]

theorem mirrors.phase (h : mirrors r) (z : ℂ) : mirrors (turn z r) := by
  intro k
  simp [turn, scalar_eval, (h k).1, (h k).2]

theorem mirrors.shift (h : mirrors r) (v : Lattice m) : mirrors (push v r) := by
  intro k
  have a := push_at r v (-k)
  have b := push_at r v k
  rw [show -k-v = -(k- -v) by abel, show -k- -v = -(k-v) by abel,
    (h _).1, (h _).2, (h (k-v)).1, (h (k-v)).2] at a
  rw [Prod.mk.injEq] at a b
  rw [a.1, a.2, b.1, b.2]
  constructor <;> ring

theorem Word.mirrors (h : Word n P Q) : MQSP.mirrors (P,Q) := by
  induction h with
  | start z _ => exact MQSP.mirrors.start z
  | append _ j z _ ih =>
    have a := (ih.shift (axis j)).phase z
    rw [gate_row] at a
    exact a

theorem front.degree {d : ℕ} {s : Bool} (h : front r j b d s)
    (hm : mirrors r) (hz : unitPhase z) :
    widthAt (turn z r).1 j = d := by
  obtain ⟨w,hw,he,hn,_⟩ := h
  apply le_antisymm
  · apply Finset.sup_le
    intro k hk
    have hnk := Finsupp.mem_support_iff.mp hk
    have hkr : r.1 k ≠ 0 := by
      intro e
      simp [turn, scalar_eval, e] at hnk
    have h₁ : k j ≤ w j := le_of_not_gt (fun e => hkr (hw _ (.inl e)).1)
    have h₂ : (-k) j ≤ w j := by
      apply le_of_not_gt
      intro he
      exact hkr ((hm k).1.symm.trans (hw _ (.inl he)).1)
    rw [Pi.neg_apply] at h₂
    omega
  · have hw' : w ∈ (turn z r).1.support := by
      apply Finsupp.mem_support_iff.mpr
      exact (scalar_eval z r.1 w).symm ▸ mul_ne_zero hz.ne_zero hn
    have hw'' := Finset.le_sup (f := fun k : Lattice m => (k j).natAbs) hw'
    unfold widthAt
    simpa only [he, Int.natAbs_natCast] using hw''

theorem exposed.ends (hr : exposed r) (hv : v ≠ 0) (j : Fin m) (b : Bool) :
    ∃ s, front (push v r) j b (widthAt r.1 j + (v j).natAbs) s := by
  rcases lt_trichotomy (v j) 0 with hn|hz|hp
  · exact ⟨false, hr.backward (.inl (by rw [Pi.neg_apply]; omega))⟩
  · have he : v j = (-v) j := by simp [hz]
    rcases signed_order hv with h|h <;> cases b
    · exact ⟨true, hr.forward (.inr ⟨he.symm,h⟩)⟩
    · exact ⟨false, hr.backward (.inr ⟨he,h⟩)⟩
    · exact ⟨false, hr.backward (.inr ⟨he,h⟩)⟩
    · exact ⟨true, hr.forward (.inr ⟨he.symm,h⟩)⟩
  · exact ⟨true, hr.forward (.inl (by rw [Pi.neg_apply]; omega))⟩

theorem exposed.degree (hr : exposed r) (hm : mirrors r) (hv : v ≠ 0)
    (hz : unitPhase z) (j : Fin m) :
    widthAt (turn z (push v r)).1 j = widthAt r.1 j + (v j).natAbs := by
  obtain ⟨_, h⟩ := hr.ends hv j true
  exact h.degree (hm.shift _) hz

theorem exposed.advance (hr : exposed r) (hm : mirrors r) (hv : v ≠ 0)
    (hz : unitPhase z) (h₁ : conj z ≠ z) (h₂ : conj z ≠ -z) :
    exposed (turn z (push v r)) := by
  intro j b
  obtain ⟨s, w, hw, he, hn, hs⟩ := hr.ends hv j b
  have ha : z + conj z ≠ 0 := fun e => h₂ (eq_neg_of_add_eq_zero_right e)
  have hd : z - conj z ≠ 0 := sub_ne_zero.mpr (Ne.symm h₁)
  rw [hr.degree hm hv hz j]
  refine ⟨w, ?_, he, ?_⟩
  · intro k hk
    obtain ⟨e,f⟩ := hw k hk
    simp [turn, scalar_eval, e, f]
  · simp only [turn, scalar_eval, hs]
    cases s
    · simp only [Bool.false_eq_true, if_false, mul_neg, ← sub_eq_add_neg, sub_neg_eq_add,
        ← sub_mul, ← add_mul]
      exact ⟨mul_ne_zero hd hn, mul_ne_zero ha hn⟩
    · simp only [if_true, ← add_mul, ← sub_mul]
      exact ⟨mul_ne_zero ha hn, mul_ne_zero hd hn⟩

/-- Every nonempty final block starts from a row with both extremal signs available. -/
inductive Grouped : Row m → Prop
  | start (z : ℂ) (h : unitPhase z) : Grouped (scalar z, 0)
  | last {r : Row m} {v : Lattice m} {z : ℂ} (h : Grouped r) (hr : exposed r)
      (hv : v ≠ 0) (hz : unitPhase z) : Grouped (turn z (push v r))

theorem Grouped.mirror (g : Grouped r) : mirrors r := by
  induction g with
  | start z _ => exact mirrors.start z
  | last _ _ _ _ ih => exact (ih.shift _).phase _

theorem Grouped.phase (g : Grouped r) (hu : unitPhase u) : Grouped (turn u r) := by
  cases g with
  | start z hz =>
    simp only [turn, scalar_mul, mul_zero]
    exact Grouped.start _ (hu.mul hz)
  | last h hr hv hz =>
    rw [turn_turn]
    exact Grouped.last h hr hv (hz.mul hu)

theorem Grouped.merge (g : Grouped r) (hr : exposed r) (hu : unitPhase u)
    (v : Lattice m) : Grouped (turn u (push v r)) := by
  by_cases hv : v = 0
  · rw [hv, push_zero]
    exact g.phase hu
  · exact Grouped.last g hr hv hu

theorem Grouped.step (g : Grouped r) (j : Fin m) (hu : unitPhase u) :
    Grouped (turn u (push (axis j) r)) := by
  cases g with
  | start z hz =>
    exact Grouped.last (Grouped.start _ hz) (expose_start hz) (axis_ne_zero j) hu
  | @last a v z h hr hv hz =>
    by_cases h₁ : conj z = z
    · rw [push_real _ _ h₁, push_push, turn_turn]
      exact h.merge hr (hz.mul hu) _
    by_cases h₂ : conj z = -z
    · rw [push_imag _ _ h₂, push_push, turn_turn]
      exact h.merge hr (hz.mul hu) _
    exact Grouped.last (Grouped.last h hr hv hz)
      (hr.advance h.mirror hv hz h₁ h₂) (axis_ne_zero j) hu

theorem Word.grouped (h : Word n P Q) : Grouped (P,Q) := by
  induction h with
  | start z hz => exact Grouped.start z hz
  | append _ j z hz ih =>
    have a := ih.step j hz
    rw [gate_row] at a
    exact a

theorem total_start (z : ℂ) : total (scalar z : Laurent m) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro k hk
  by_cases e : 0 = k
  · subst k
    simp
  · have h := Finsupp.mem_support_iff.mp hk
    simp [scalar, AddMonoidAlgebra.single_apply, e] at h

theorem exposed.total (hr : exposed r) (hm : mirrors r) (hv : v ≠ 0)
    (hz : unitPhase z) :
    MQSP.total (turn z (push v r)).1 = MQSP.total r.1 + cost v := by
  simp only [MQSP.total, hr.degree hm hv hz, Finset.sum_add_distrib, cost]

theorem cost_pos (hv : v ≠ 0) : 0 < cost v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨i, Finset.mem_univ _, Int.natAbs_pos.mpr hi⟩

theorem cost_sub (h : 0 < v j) : cost (v - axis j) + 1 = cost v := by
  have f : ∀ i, (v i).natAbs = ((v-axis j) i).natAbs + if j = i then 1 else 0 := by
    intro i
    by_cases e : j = i
    · subst i
      simp [axis]
      omega
    · simp [axis,e]
  unfold cost
  conv => rhs; arg 2; ext i; rw [f i]
  simp [Finset.sum_add_distrib]

theorem cost_neg (v : Lattice m) : cost (-v) = cost v := by simp [cost]

theorem cost_add (h : v j < 0) : cost (v + axis j) + 1 = cost v := by
  have hs := cost_sub (v := -v) (j := j) (by simpa using h)
  rwa [cost_neg, show -v-axis j = -(v+axis j) by abel, cost_neg] at hs

theorem signed_path (v : Lattice m) : Path (cost v) v := by
  by_cases h : v = 0
  · subst v
    simpa [cost] using (Path.nil (m := m))
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  change v j ≠ 0 at hj
  rcases lt_or_gt_of_ne hj with hn|hp
  · have hs := cost_add hn
    have p := (signed_path (v+axis j)).bwd j
    rwa [hs, add_neg_cancel_right] at p
  · have hs := cost_sub hp
    have p := (signed_path (v-axis j)).fwd j
    rwa [hs, sub_add_cancel] at p
termination_by cost v
decreasing_by
  · exact Nat.lt_of_succ_le (cost_add hn).le
  · exact Nat.lt_of_succ_le (cost_sub hp).le

theorem Grouped.minimum (h : Grouped r) : legal (total r.1) r := by
  induction h with
  | start z hz =>
    simp only [total_start]
    exact Word.start z hz
  | @last a v z g hr hv hz ih =>
    rw [hr.total g.mirror hv hz]
    exact ((signed_path v).use ih).phase z hz

def fits (c : Count m) (k : Lattice m) : Prop :=
  ∀ j, (k j).natAbs ≤ c j ∧ (k j).natAbs % 2 = c j % 2

def inBox (c : Count m) (r : Row m) : Prop :=
  ∀ k, ¬ fits c k → r.1 k = 0 ∧ r.2 k = 0

variable {c : Count m} {p q : Poly m}

theorem fits.next (h : fits c x) (e : x = y - axis j ∨ x = y - -axis j) :
    fits (c+stepCount j) y := by
  intro i
  obtain ⟨hle, hp⟩ := h i
  by_cases he : j = i
  · subst i
    rcases e with rfl|rfl <;>
      simp only [axis, stepCount, Pi.sub_apply, Pi.neg_apply, if_true, Finsupp.add_apply,
        Finsupp.single_eq_same] at * <;>
      rcases Int.natAbs_eq (y j) with ht|ht <;> omega
  · rcases e with rfl|rfl <;>
      simp [axis, stepCount, Finsupp.single_apply, he] at hle hp ⊢ <;> exact ⟨hle,hp⟩

theorem inBox.step (h : inBox c r) (j : Fin m) (z : ℂ) :
    inBox (c+stepCount j) (turn z (push (axis j) r)) := by
  intro k hk
  have a := h (k-axis j) (fun hx => hk (hx.next (.inl rfl)))
  have b := h (k- -axis j) (fun hx => hk (hx.next (.inr rfl)))
  obtain ⟨e,f⟩ := push_at_zero r (axis j) k a b
  simp [turn, scalar_eval, e, f]

theorem Built.box (h : Built n c p q) :
    inBox c (render c p, render c q) := by
  induction h with
  | start z _ =>
    rw [render_C, render_zero]
    intro k hk
    have e : 0 ≠ k := by
      rintro rfl
      exact hk (by simp [fits])
    simp [scalar, AddMonoidAlgebra.single_apply, e]
  | append _ j z _ ih =>
    rw [render_left, render_right]
    have b := ih.step j z
    rwa [gate_row] at b

theorem Built.size (h : Built n c p q) : ∑ i, c i = n := by
  induction h with
  | start => simp
  | append _ j _ _ ih =>
    simp [Finset.sum_add_distrib, stepCount, Finsupp.single_apply, ih]

theorem Word.nonzero (h : Word n P Q) : P ≠ 0 := by
  intro he
  exact h.endpoint.1.ne_zero (by rw [he, map_zero])

theorem Built.box_exact (h : Built n c p q) (j : Fin m) :
    ∃ a : ℕ, c j = widthAt (render c p) j + 2*a := by
  have hn : (render c p).support.Nonempty := Finsupp.support_nonempty_iff.mpr h.word.nonzero
  obtain ⟨k, hk, he⟩ := Finset.exists_mem_eq_sup _ hn (fun k => (k j).natAbs)
  have hf : fits c k := by
    by_contra e
    exact (Finsupp.mem_support_iff.mp hk) (h.box _ e).1
  obtain ⟨_,_⟩ := hf j
  refine ⟨(c j - (k j).natAbs)/2, ?_⟩
  unfold widthAt
  rw [he]
  omega

theorem Word.length (h : Word n P Q) : ∃ a : ℕ, n = total P + 2*a := by
  obtain ⟨c,p,q,b,rfl,rfl⟩ := h.lift
  choose a ha using b.box_exact
  refine ⟨∑ i, a i, ?_⟩
  rw [← b.size]
  simp only [ha, Finset.sum_add_distrib, ← Finset.mul_sum, total]

/-- All cancellations and all unused coordinates are accounted for. -/
theorem exact_lengths (j₀ : Fin m) (n : ℕ) (P Q : Laurent m) :
    Word n P Q ↔ Word (total P) P Q ∧ ∃ a : ℕ, n = total P + 2*a := by
  constructor
  · intro h
    exact ⟨h.grouped.minimum, h.length⟩
  · rintro ⟨h,a,rfl⟩
    exact legal.pad_more (r := (P,Q)) h j₀ a

def degrees (P : Laurent m) : Count m :=
  Finsupp.equivFunOnFinite.symm (widthAt P)

theorem Built.minimal_counts (h : Built n c p q) (he : n = total (render c p)) :
    c = degrees (render c p) := by
  have le : ∀ i ∈ Finset.univ, widthAt (render c p) i ≤ c i := by
    intro i _
    obtain ⟨k,hk⟩ := h.box_exact i
    omega
  have hsum : (∑ i, widthAt (render c p) i) = ∑ i, c i := he.symm.trans h.size.symm
  ext j
  exact ((Finset.sum_eq_sum_iff_of_le le).mp hsum j (Finset.mem_univ _)).symm

/-- The ratio is tested on the whole upper face, at positive degree. -/
def face (r : Row m) (j : Fin m) (u : ℂ) : Prop :=
  0 < widthAt r.1 j ∧ unitPhase u ∧
    ∀ k, k j = (widthAt r.1 j : ℤ) → r.1 k = u^2 * r.2 k

theorem exposed.above (hr : exposed r) (h : (widthAt r.1 j : ℤ) < x j) :
    r.1 x = 0 ∧ r.2 x = 0 := by
  obtain ⟨w,hw,he,_⟩ := hr j true
  exact hw _ (.inl (he.trans_lt h))

theorem phase_sq (hz : unitPhase z) : z^2 * conj z = z := by
  rw [sq, mul_assoc, show z * conj z = 1 from hz, mul_one]

theorem flip_sq (z : ℂ) : (-Complex.I*z)^2 = -(z^2) := by
  rw [mul_pow, neg_sq, sq Complex.I, Complex.I_mul_I, neg_one_mul]

theorem flip_unit (hz : unitPhase z) : unitPhase (-Complex.I*z) := by
  have hi : unitPhase (-Complex.I) := by simpa only [Complex.conj_I] using i_phase.bar
  exact hi.mul hz

theorem exposed.pass_pos (hr : exposed r) (hm : mirrors r) (hz : unitPhase z)
    (hp : 0 < v j) : face (turn z (push v r)) j z := by
  have hv : v ≠ 0 := by intro h; simp [h] at hp
  unfold face
  rw [hr.degree hm hv hz]
  refine ⟨by omega, hz, ?_⟩
  intro k hk
  obtain ⟨a,c⟩ := hr.above (x := k- -v) (j := j) (by
    rw [Pi.sub_apply, Pi.neg_apply]
    omega)
  have h := push_at r v k
  simp only [a, c, sub_zero, add_zero, Prod.mk.injEq] at h
  simp only [turn, scalar_eval, h.1, h.2, ← mul_assoc, phase_sq hz]

theorem exposed.pass_neg (hr : exposed r) (hm : mirrors r) (hz : unitPhase z)
    (hn : v j < 0) : face (turn z (push v r)) j (-Complex.I*z) := by
  have hv : v ≠ 0 := by intro h; simp [h] at hn
  unfold face
  rw [hr.degree hm hv hz]
  refine ⟨by omega, flip_unit hz, ?_⟩
  intro k hk
  obtain ⟨a,c⟩ := hr.above (x := k-v) (j := j) (by rw [Pi.sub_apply]; omega)
  have h := push_at r v k
  simp only [a, c, add_zero, zero_add, zero_sub, Prod.mk.injEq] at h
  rw [flip_sq]
  simp only [turn, scalar_eval, h.1, h.2, mul_neg, neg_mul, neg_neg,
    ← mul_assoc, phase_sq hz]

theorem front.force {d : ℕ} {s : Bool} (h : front r j b d s) (hz : unitPhase z)
    (he : widthAt (turn z r).1 j = d) (hf : face (turn z r) j u) :
    u^2 = if s then z^2 else -(z^2) := by
  obtain ⟨w,_,hw,hn,hq⟩ := h
  have hw' := hf.2.2 w (by rw [he,hw])
  simp only [turn, scalar_eval, hq] at hw'
  apply mul_right_cancel₀ (mul_ne_zero hz.bar.ne_zero hn)
  cases s
  · simp only [Bool.false_eq_true, if_false, mul_neg] at hw' ⊢
    rw [neg_mul, ← mul_assoc (z^2), phase_sq hz, hw', neg_neg]
  · simp only [if_true] at hw' ⊢
    rw [← mul_assoc (z^2), phase_sq hz, hw']

theorem exposed.impossible (hr : exposed r) (hm : mirrors r) (hv : v ≠ 0)
    (hz : unitPhase z) (he : v j = 0) (hf : face (turn z (push v r)) j u) : False := by
  have c : v j = (-v) j := by simp [he]
  have ha : ∃ b, below j b (-v) v := by
    rcases signed_order hv with h|h
    · exact ⟨false, .inr ⟨c.symm,h⟩⟩
    · exact ⟨true, .inr ⟨c.symm,h⟩⟩
  have hd : ∃ b, below j b v (-v) := by
    rcases signed_order hv with h|h
    · exact ⟨true, .inr ⟨c,h⟩⟩
    · exact ⟨false, .inr ⟨c,h⟩⟩
  obtain ⟨_,a⟩ := ha
  obtain ⟨_,d⟩ := hd
  have e := ((hr.forward a).force hz (hr.degree hm hv hz j) hf).symm.trans
    ((hr.backward d).force hz (hr.degree hm hv hz j) hf)
  have hn : z^2 = -(z^2) := e
  have hzero : (2 : ℂ)*z^2 = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp hn
  exact (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (pow_ne_zero _ hz.ne_zero)) hzero

/-- Flipping a square root only changes the common sign of the prefix row. -/
theorem legal.peel_same (he : u^2 = z^2)
    (hs : legal n (peel j z r)) : legal n (peel j u r) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with a|a
  · rwa [a]
  · have hn : unitPhase (-1) := by simp [unitPhase]
    have h' := hs.phase _ hn
    rw [a, peel, show conj (-z) = conj z * -1 by simp, ← turn_turn,
      push_real _ _ (by simp : conj (-1 : ℂ) = -1)]
    exact h'

theorem exposed.peel_any (hr : exposed r) (g : Grouped r) (hv : v ≠ 0)
    (hz : unitPhase z) (hf : face (turn z (push v r)) j u) :
    legal (MQSP.total (turn z (push v r)).1 - 1) (peel j u (turn z (push v r))) := by
  have hm := g.mirror
  have hd := hr.degree hm hv hz j
  rw [hr.total hm hv hz]
  rcases lt_trichotomy (v j) 0 with hn|he|hp
  · have e := (hr.backward (v := v) (j := j) (b := true)
      (.inl (by rw [Pi.neg_apply]; omega))).force hz hd hf
    apply legal.peel_same (z := -Complex.I*z) (by rw [flip_sq]; exact e)
    have hw : turn (-Complex.I*z) (push (axis j) (turn Complex.I (push (v+axis j) r))) =
        turn z (push v r) := by
      rw [push_imag _ _ Complex.conj_I, push_push, add_neg_cancel_right, turn_turn,
        ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    rw [← hw, peel_turn j (flip_unit hz), ← cost_add hn, ← Nat.add_assoc, Nat.add_sub_cancel]
    exact ((signed_path _).use g.minimum).phase _ i_phase
  · exact (hr.impossible hm hv hz he hf).elim
  · have e := (hr.forward (v := v) (j := j) (b := true)
      (.inl (by rw [Pi.neg_apply]; omega))).force hz hd hf
    apply legal.peel_same (z := z) e
    have hw : push (axis j) (push (v-axis j) r) = push v r := by
      rw [push_push, sub_add_cancel]
    rw [← hw, peel_turn j hz, ← cost_sub hp, ← Nat.add_assoc, Nat.add_sub_cancel]
    exact (signed_path _).use g.minimum

theorem Grouped.face_exists (g : Grouped r) (ht : 0 < total r.1) :
    ∃ j u, face r j u ∧ u ∈ trials r := by
  cases g with
  | start z hz => simp [total_start] at ht
  | @last a v z h hr hv hz =>
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
    change v j ≠ 0 at hj
    obtain ⟨b, hb⟩ : ∃ b, face (turn z (push v a)) j b := by
      rcases lt_or_gt_of_ne hj with hl|hl
      · exact ⟨_, hr.pass_neg h.mirror hz hl⟩
      · exact ⟨_, hr.pass_pos h.mirror hz hl⟩
    refine ⟨j,b,hb, detects.mem ?_ hb.2.1⟩
    obtain ⟨_,w,_,he,hn,hq⟩ := hr.ends hv j true
    refine ⟨w, ?_, .inl (hb.2.2 w (by rw [hr.degree h.mirror hv hz]; exact he))⟩
    simp only [turn, scalar_eval, hq]
    exact mul_ne_zero hz.bar.ne_zero (by split <;> simp [hn])

/-- Any passing signal and either root give a realizable prefix of exact
length one less. In particular the decision procedure needs no backtracking. -/
theorem greedy_step (h : legal n r) (hf : face r j u) :
    legal (total r.1-1) (peel j u r) := by
  have g : Grouped r := h.grouped
  cases g with
  | start z hz =>
    have he : 0 < total (scalar z : Laurent m) :=
      Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨j, Finset.mem_univ _,hf.1⟩
    rw [total_start] at he
    omega
  | last g hr hv hz => exact hr.peel_any g hv hz hf

theorem prefix_length (h : legal (n+1) r) (he : total r.1 = n+1)
    (hf : face r j u) :
    legal n (peel j u r) ∧ total (peel j u r).1 = n := by
  have ha := greedy_step h hf
  rw [he, Nat.add_sub_cancel] at ha
  have hw : Word n (peel j u r).1 (peel j u r).2 := ha
  have s := hw.grouped.minimum.step j u hf.2.1
  change legal (total (peel j u r).1 + 1) (turn u (push (axis j) (peel j u r))) at s
  rw [turn_peel _ hf.2.1] at s
  have h' : Word (total (peel j u r).1 + 1) r.1 r.2 := s
  obtain ⟨k,hk⟩ := hw.length
  obtain ⟨t,ht⟩ := h'.length
  exact ⟨ha, by omega⟩

/-- Only finitely many coefficients need be compared. -/
def sliceOK (r : Row m) (j : Fin m) (u : ℂ) : Prop :=
  0 < widthAt r.1 j ∧ ∀ k ∈ r.1.support ∪ r.2.support,
    k j = (widthAt r.1 j : ℤ) → r.1 k = u^2 * r.2 k

def rootsAt (r : Row m) (j : Fin m) : Finset ℂ := (trials r).filter (sliceOK r j)

def usable (r : Row m) := Finset.univ.filter fun j => (rootsAt r j).Nonempty

theorem rootsAt_spec (hu : u ∈ rootsAt r j) : face r j u := by
  obtain ⟨ha,hp,hm⟩ := Finset.mem_filter.mp hu
  refine ⟨hp,trials_unit ha,?_⟩
  intro k hk
  by_cases h : k ∈ r.1.support ∪ r.2.support
  · exact hm k h hk
  · simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at h
    rw [h.1,h.2,mul_zero]

theorem Grouped.usable (h : Grouped r) (ht : 0 < total r.1) :
    (MQSP.usable r).Nonempty := by
  obtain ⟨j,u,hf,hu⟩ := h.face_exists ht
  exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,
    Finset.mem_filter.mpr ⟨hu, hf.1, fun k _ => hf.2.2 k⟩⟩⟩

/-- First passing signal and any passing square root at that signal. -/
def pick (r : Row m) (h : (usable r).Nonempty) : Fin m × ℂ :=
  let j := (usable r).min' h
  let hs : (rootsAt r j).Nonempty := (Finset.mem_filter.mp ((usable r).min'_mem h)).2
  (j,Classical.choose hs)

theorem pick_face (h : (usable r).Nonempty) :
    face r (pick r h).1 (pick r h).2 := by
  unfold pick
  exact rootsAt_spec (Classical.choose_spec _)

/-- One recursive call on the inverse row. The length test rules out
a degree loss or a proposed pair that was never minimal. -/
def greedy : ℕ → Row m → Option (Circuit m)
  | 0, s => if initialRow s then some (.start (s.1 0)) else none
  | t+1, s =>
    if h : total s.1 = t+1 ∧ (usable s).Nonempty then
      let a := pick s h.2
      (greedy t (peel a.1 a.2 s)).map fun c => c.append a.1 a.2
    else none

theorem greedy_sound {c : Circuit m} (h : greedy n r = some c) :
    c.valid ∧ c.steps = n ∧ c.row = r := by
  induction n generalizing r c with
  | zero =>
    rw [greedy] at h
    split at h
    · rename_i hg
      have he := Option.some.inj h
      subst c
      exact ⟨hg.1,rfl,hg.2⟩
    · contradiction
  | succ n ih =>
    rw [greedy] at h
    split at h
    · rename_i hh
      have hf := pick_face hh.2
      obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hv,hn,he⟩ := ih ha
      refine ⟨⟨hv,hf.2.1⟩,congrArg Nat.succ hn,?_⟩
      rw [Circuit.row,he,turn_peel _ hf.2.1]
    · contradiction

theorem greedy_complete (h : legal n r) (he : total r.1 = n) :
    ∃ c, greedy n r = some c := by
  induction n generalizing r with
  | zero =>
    rw [greedy,if_pos ((legal_zero_iff r).mp h)]
    exact ⟨_,rfl⟩
  | succ n ih =>
    have g : Grouped r := h.grouped
    have hh := And.intro he (g.usable (by omega))
    obtain ⟨ha,hd⟩ := prefix_length h he (pick_face hh.2)
    obtain ⟨c,hc⟩ := ih ha hd
    rw [greedy,dif_pos hh]
    dsimp only
    rw [hc]
    exact ⟨_,rfl⟩

theorem greedy_pair (j₀ : Fin m) (n : ℕ) (P Q : Laurent m) :
    Word n P Q ↔ (∃ a : ℕ, n = total P + 2*a) ∧
      ∃ c, greedy (total P) (P,Q) = some c := by
  rw [exact_lengths j₀ n P Q]
  constructor
  · rintro ⟨h,he⟩
    exact ⟨he,greedy_complete h rfl⟩
  · rintro ⟨he,c,hc⟩
    obtain ⟨hv,hn,hr⟩ := greedy_sound hc
    have hw := Circuit.valid_legal hv
    rw [hn,hr] at hw
    exact ⟨hw,he⟩

theorem Word.minimal_lift (h : Word n P Q) :
    Built (total P) (degrees P) (encode (degrees P) P) (encode (degrees P) Q) ∧
    render (degrees P) (encode (degrees P) P) = P ∧
    render (degrees P) (encode (degrees P) Q) = Q := by
  have hn : Word (total P) P Q := h.grouped.minimum
  obtain ⟨c,p,q,hb,hp,hq⟩ := hn.lift
  have he := hb.minimal_counts (congrArg total hp.symm)
  rw [hp] at he
  subst c
  have ep : encode (degrees P) P = p := by
    calc
      _ = encode (degrees P) (render (degrees P) p) := congrArg _ hp.symm
      _ = _ := encode_render _ _
  have eq : encode (degrees P) Q = q := by
    calc
      _ = encode (degrees P) (render (degrees P) q) := congrArg _ hq.symm
      _ = _ := encode_render _ _
  rw [ep,eq]
  exact ⟨hb,hp,hq⟩

/-- Inversion, parity and the exact centered box at the minimum. -/
theorem Word.symmetries (h : Word n P Q) :
    MQSP.mirrors (P,Q) ∧ inBox (degrees P) (P,Q) := by
  obtain ⟨b,hp,hq⟩ := h.minimal_lift
  have a := b.box
  rw [hp,hq] at a
  exact ⟨h.mirrors,a⟩

def coreResidual (P : Laurent m) :=
  residual (degrees P) (encode (degrees P) P)

def compressed (P : Laurent m) : Finset (Laurent m) :=
  ((factorsToTest (coreResidual P)).image (render (degrees P))).filter fun Q =>
    unitPhase (endpoint P) ∧ mirrors (P,Q) ∧ inBox (degrees P) (P,Q)

theorem Word.compressed_cover (h : Word n P Q) :
    ∃ z, unitPhase z ∧ scalar z * Q ∈ compressed P := by
  obtain ⟨b,_,hq⟩ := h.minimal_lift
  obtain ⟨z,hz,hmem⟩ := factorsToTest_cover b.residual_eq
  refine ⟨z,hz,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_,hmem,?_⟩,
    h.endpoint.1,(h.rotate z hz).symmetries⟩⟩
  rw [render_scale,hq]

theorem compressed_zero (h : coreResidual P = 0) (hq : Q ∈ compressed P) : Q = 0 := by
  obtain ⟨q,hf,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hq).1
  have he := (cc_product_zero q).mp ((factorsToTest_sound hf).trans h)
  rw [he,render_zero]

def Circuit.extend (j₀ : Fin m) : ℕ → Circuit m → Circuit m
  | 0, c => c
  | k+1, c => (extend j₀ k c).pad j₀

theorem Circuit.extends (j₀ : Fin m) (k : ℕ) {c : Circuit m} (hv : c.valid) :
    (extend j₀ k c).valid ∧ (extend j₀ k c).steps = c.steps + 2*k ∧
      (extend j₀ k c).row = c.row := by
  induction k with
  | zero => simpa only [extend, Nat.mul_zero,Nat.add_zero,and_self, and_true] using hv
  | succ k ih =>
    rw [extend,pad_row,ih.2.2]
    refine ⟨pad_valid _ ih.1,?_,rfl⟩
    simp [pad,steps,ih.2.1,Nat.mul_succ,Nat.add_assoc]

/-- The length test is evaluated before building the list. Each tested
complement has exactly one greedy reduction path. -/
def synthesize (j₀ : Fin m) (n : ℕ) (P : Laurent m) : Finset (Circuit m) :=
  let k := (n-total P)/2
  if n = total P + 2*k then
    (compressed P).biUnion fun Q =>
      ((greedy (total P) (P,Q)).map (Circuit.extend j₀ k)).toFinset
  else ∅


theorem synthesize_sound (j₀ : Fin m) {c : Circuit m} (h : c ∈ synthesize j₀ n P) :
    c.valid ∧ c.steps = n ∧ c.row.1 = P ∧ c.row.2 ∈ compressed P := by
  unfold synthesize at h
  dsimp only at h
  split at h
  · rename_i he
    obtain ⟨B,hB,hc⟩ := Finset.mem_biUnion.mp h
    rw [Option.mem_toFinset,Option.mem_def,Option.map_eq_some_iff] at hc
    obtain ⟨a,ha,rfl⟩ := hc
    obtain ⟨hv,hn,hr⟩ := greedy_sound ha
    obtain ⟨hv',hn',hr'⟩ := Circuit.extends j₀ ((n-total P)/2) hv
    rw [hn',hr',hr,hn]
    exact ⟨hv',he.symm,rfl,hB⟩
  · simp at h

/-- The four entries of every answer at the requested length. -/
theorem synthesize_matrix (j₀ : Fin m) {c : Circuit m} (h : c ∈ synthesize j₀ n P) :
    c.valid ∧ c.steps = n ∧ c.matrix = !![P,c.row.2; -adjoint c.row.2,adjoint P] := by
  obtain ⟨hv,hn,he,_⟩ := synthesize_sound j₀ h
  exact ⟨hv,hn,by rw [c.matrix_eq,he]; rfl⟩

/-- Exact phase-class coverage from a single residual, for every length. -/
theorem synthesize_classes (j₀ : Fin m) (n : ℕ) (P Q : Laurent m) :
    Word n P Q ↔ ∃ c ∈ synthesize j₀ n P, ∃ z, unitPhase z ∧ Q = scalar z * c.row.2 := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := h.length
    have he : n = total P + 2*((n-total P)/2) := by omega
    obtain ⟨z,hz,hq⟩ := h.compressed_cover
    obtain ⟨a,ha⟩ := ((greedy_pair j₀ _ _ _).mp (h.rotate z hz)).2
    obtain ⟨hv,_,hr⟩ := greedy_sound ha
    refine ⟨Circuit.extend j₀ ((n-total P)/2) a,?_,conj z,hz.bar,?_⟩
    · unfold synthesize
      dsimp only
      rw [if_pos he]
      refine Finset.mem_biUnion.mpr ⟨_,hq,?_⟩
      rw [Option.mem_toFinset,Option.mem_def,ha]
      rfl
    · rw [(Circuit.extends _ _ hv).2.2,hr]
      change Q = scalar (conj z) * (scalar z * Q)
      rw [← mul_assoc,scalar_mul,mul_comm (conj z),show z * conj z = 1 from hz,scalar_one,one_mul]
  · rintro ⟨c,hc,z,hz,rfl⟩
    obtain ⟨hv,hn,hp,_⟩ := synthesize_sound j₀ hc
    have hw : Word c.steps c.row.1 c.row.2 := Circuit.valid_legal hv
    rw [hn,hp] at hw
    exact hw.rotate z hz

theorem synthesize_iff (j₀ : Fin m) (n : ℕ) (P : Laurent m) :
    (synthesize j₀ n P).Nonempty ↔ ∃ Q, Word n P Q := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨hv,hn,hp,_⟩ := synthesize_sound j₀ hc
    have hw : Word c.steps c.row.1 c.row.2 := Circuit.valid_legal hv
    rw [hn,hp] at hw
    exact ⟨_,hw⟩
  · rintro ⟨Q,hQ⟩
    obtain ⟨c,hc,_⟩ := (synthesize_classes j₀ n P Q).mp hQ
    exact ⟨c,hc⟩

theorem greedy_synthesis (hm : 2 ≤ m) (n : ℕ) (P : Laurent m) :
    (synthesize (⟨0, by omega⟩ : Fin m) n P).Nonempty ↔
      ∃ a : Angles m, a.word.steps = n ∧ a.word.matrix 0 0 = P := by
  rw [← real_synthesis hm, synthesize_iff,recover_iff]

theorem spectrum (hm : 2 ≤ m) (n : ℕ) (P : Laurent m) :
    (∃ a : Angles m, a.word.steps = n ∧ a.word.matrix 0 0 = P) ↔
      (synthesize (⟨0, by omega⟩ : Fin m) (total P) P).Nonempty ∧
      ∃ k : ℕ, n = total P + 2*k := by
  rw [← greedy_synthesis hm,synthesize_iff,synthesize_iff]
  constructor
  · rintro ⟨Q,hQ⟩
    exact ⟨⟨Q,hQ.grouped.minimum⟩,hQ.length⟩
  · rintro ⟨⟨Q,hQ⟩,k,rfl⟩
    exact ⟨Q,legal.pad_more (r := (P,Q)) hQ ⟨0,by omega⟩ k⟩


theorem render_conjugate (c : Count m) (p : Poly m) (w : Lattice m) :
    render c (cc p) w = conj (render c p w) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add,render_add,render_add,add_eval,add_eval,hp,hq,map_add]
  | monomial e z =>
    rw [cc,MvPolynomial.map_monomial,render_mono,render_mono]
    simp only [AddMonoidAlgebra.single_apply]
    split <;> simp

theorem render_adjoint (c : Count m) (p : Poly m) (k : Lattice m) :
    adjoint (render c p) k = render c (cc p) (-k) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [render_add,map_add,map_add,render_add,add_eval,add_eval,hp,hq]
  | monomial e a =>
    rw [render_mono,adjoint_single,cc,MvPolynomial.map_monomial,render_mono]
    simp only [AddMonoidAlgebra.single_apply, neg_eq_iff_eq_neg]

theorem render_weight (c : Count m) : render (c+c) (weight c) = (1 : Laurent m) := by
  have e : expandExp (c+c) c = 0 := by
    funext j
    simp only [expandExp,Finsupp.add_apply,Nat.cast_add,Pi.zero_apply]
    omega
  rw [weight,render_mono,e]
  rfl

/-- The polynomial being factored is exactly the negative Laurent
residual when rendered with the doubled count vector. -/
theorem residual_identity (h : render (degrees P) (encode (degrees P) P) = P)
    (hi : ∀ k, P (-k) = P k) :
    render (degrees P + degrees P) (coreResidual P) = -(1-P*adjoint P) := by
  have he : render (degrees P) (cc (encode (degrees P) P)) = adjoint P := by
    apply AddMonoidAlgebra.ext
    intro k
    have a := render_adjoint (degrees P) (encode (degrees P) P) k
    rw [h] at a
    rw [a,render_conjugate,render_conjugate,h,hi]
  rw [coreResidual,residual,render_sub,render_mul,render_weight,h,he,neg_sub]

theorem Word.norm_identity (h : Word n P Q) : P * adjoint P + Q * adjoint Q = 1 := by
  obtain ⟨b,hp,hq⟩ := h.minimal_lift
  have f := residual_identity hp (fun k => (h.mirrors k).1)
  unfold coreResidual at f
  rw [← b.residual_eq,render_mul,hq] at f
  have e : render (degrees P) (cc (encode (degrees P) Q)) = -adjoint Q := by
    apply AddMonoidAlgebra.ext
    intro k
    have a := render_adjoint (degrees P) (encode (degrees P) Q) k
    rw [hq] at a
    change _ = -(adjoint Q k)
    rw [a,render_conjugate,render_conjugate,hq,(h.mirrors k).2,map_neg,neg_neg]
  rw [e,mul_neg,neg_inj] at f
  rw [f,add_sub_cancel]

theorem Word.zero_residual (h : Word n P Q) :
    (1 - P * adjoint P = 0) ↔ Q = 0 := by
  obtain ⟨b,hp,hq⟩ := h.minimal_lift
  have f := residual_identity hp (fun k => (h.mirrors k).1)
  constructor
  · intro e
    rw [e,neg_zero,coreResidual,← b.residual_eq] at f
    have b' := congrArg (encode (degrees P + degrees P)) f
    rw [encode_render,show encode (degrees P + degrees P) 0 = 0 from Finsupp.mapDomain_zero,
      cc_product_zero] at b'
    rw [b',render_zero] at hq
    exact hq.symm
  · rintro rfl
    have a := h.norm_identity
    rw [zero_mul,add_zero] at a
    rw [a,sub_self]

theorem Word.zero_partner (h : Word n P 0) : ∃ z, unitPhase z ∧ P = scalar z := by
  have ht : total P = 0 := by
    by_contra hz
    obtain ⟨j,u,_,hu⟩ := h.grouped.face_exists (Nat.pos_of_ne_zero hz)
    simp [trials] at hu
  have hg : legal (total P) (P,0) := h.grouped.minimum
  rw [ht,legal_zero_iff] at hg
  exact ⟨P 0,hg.1,(congrArg Prod.fst hg.2).symm⟩

theorem phase_only (j₀ : Fin m) (n : ℕ) (z : ℂ) :
    (synthesize j₀ n (scalar z)).Nonempty ↔ unitPhase z ∧ ∃ k : ℕ, n = 2*k := by
  rw [synthesize_iff]
  constructor
  · rintro ⟨Q,h⟩
    have a := h.endpoint.1
    rw [scalar,endpoint_single] at a
    obtain ⟨k,hk⟩ := h.length
    rw [total_start,zero_add] at hk
    exact ⟨a,k,hk⟩
  · rintro ⟨hz,k,rfl⟩
    have hs : legal 0 ((scalar z,0) : Row m) := Word.start _ hz
    exact ⟨0,by simpa only [zero_add] using hs.pad_more j₀ k⟩

theorem greedy_zero (j₀ : Fin m) (n : ℕ) : synthesize j₀ n 0 = ∅ := by
  by_contra h
  obtain ⟨_,hw⟩ := (synthesize_iff j₀ n 0).mp (Finset.nonempty_iff_ne_empty.mpr h)
  exact hw.nonzero rfl

end MQSP
