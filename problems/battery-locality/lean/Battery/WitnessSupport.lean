import Battery.WitnessTerms

/-!
# Qubit supports of the witness

The predicates here spell out tensoring with the identity in basis entries.
Every battery term acts on its named sites and is the identity on the entire
auxiliary space. Every charger term may also act on the auxiliary space.
-/

noncomputable section

namespace Battery.Witness

open Finset Matrix

variable {ι : Type} [LinearOrder ι]

/-- The diagonal names a private site. Off the diagonal, `(i,j)` and `(j,i)`
name the same pair site. -/
def site (i j : ι) : Site ι :=
  if h : i < j then .inr ⟨(i, j), h⟩
  else if h : j < i then .inr ⟨(j, i), h⟩
  else .inl i

def other (i : ι) : Site ι → ι
  | .inl j => j
  | .inr p => if p.val.1 = i then p.val.2 else p.val.1

theorem site_injective (i : ι) : Function.Injective (site i) := by
  have hleft : Function.LeftInverse (other i) (site i) := by
    intro j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [site, other, h]
    · simp [site, other]
    · simp [site, other, h, not_lt.mpr h.le, h.ne]
  exact hleft.injective

variable [Fintype ι]

def bSupport (i : ι) : Finset (Site ι) := univ.image (site i)
def cSupport (i : ι) : Finset (Site ι) := {.inl i}

theorem bSupport_card (i : ι) : (bSupport i).card = Fintype.card ι := by
  rw [bSupport, card_image_of_injective _ (site_injective i), card_univ]

omit [Fintype ι] in
theorem cSupport_card (i : ι) : (cSupport i).card = 1 := card_singleton _

theorem private_mem (i j : ι) : Sum.inl j ∈ bSupport i ↔ i = j := by
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := mem_image.mp h
    rcases lt_trichotomy i k with h | rfl | h
    · simp [site, h] at hk
    · simpa [site] using hk
    · simp [site, h, not_lt.mpr h.le] at hk
  · intro h
    subst j
    exact mem_image.mpr ⟨i, mem_univ _, by simp [site]⟩

theorem edge_mem (i : ι) (p : Edge ι) :
    Sum.inr p ∈ bSupport i ↔ i = p.val.1 ∨ i = p.val.2 := by
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := mem_image.mp h
    rcases lt_trichotomy i k with h | rfl | h
    · rw [site, dif_pos h] at hk
      exact Or.inl (congrArg (fun q : Edge ι => q.val.1) (Sum.inr.inj hk))
    · simp [site] at hk
    · rw [site, dif_neg (not_lt.mpr h.le), dif_pos h] at hk
      exact Or.inr (congrArg (fun q : Edge ι => q.val.2) (Sum.inr.inj hk))
  · rcases p with ⟨⟨a, b⟩, h⟩
    change a < b at h
    intro hi
    change i = a ∨ i = b at hi
    rcases hi with ha | hb
    · subst i
      exact mem_image.mpr ⟨b, mem_univ _, by simp [site, h]⟩
    · subst i
      exact mem_image.mpr ⟨a, mem_univ _, by simp [site, h, not_lt.mpr h.le]⟩

/-- Cut a string of computational basis bits down to the indicated sites. -/
def cut (s : Finset (Site ι)) (x : Bits ι) : ↥s → Bool := fun q => x q.val

def agreeOff (s : Finset (Site ι)) (x y : Bits ι) : Prop :=
  ∀ q, q ∉ s → x q = y q

instance (s : Finset (Site ι)) (x y : Bits ι) : Decidable (agreeOff s x y) := by
  unfold agreeOff
  infer_instance

omit [Fintype ι] in
theorem cut_eq_iff {s : Finset (Site ι)} {x y : Bits ι} (h : agreeOff s x y) :
    cut s x = cut s y ↔ x = y := by
  constructor
  · intro he
    funext q
    by_cases hq : q ∈ s
    · exact congrFun he ⟨q, hq⟩
    · exact h q hq
  · rintro rfl
    rfl

/-- On the complement of `s`, including the entire auxiliary register, the
matrix is an identity factor. -/
def BatteryOn (s : Finset (Site ι)) (A : Op ι) : Prop :=
  ∃ m : Matrix (↥s → Bool) (↥s → Bool) ℂ, ∀ x y,
    A x y = if agreeOff s x.1 y.1 ∧ x.2 = y.2 then m (cut s x.1) (cut s y.1) else 0

/-- The auxiliary register is available to the local charging operator. -/
def ChargerOn (s : Finset (Site ι)) (A : Op ι) : Prop :=
  ∃ m : Matrix ((↥s → Bool) × Aux ι) ((↥s → Bool) × Aux ι) ℂ, ∀ x y,
    A x y = if agreeOff s x.1 y.1 then m (cut s x.1, x.2) (cut s y.1, y.2) else 0

def bAct (i : ι) : Site ι → Bool → Bool
  | .inl _ => id
  | .inr p => fun b => if p.val.1 = i then !b else b

omit [Fintype ι] in
theorem bFlip_apply (i : ι) (x : Basis ι) (q : Site ι) :
    (bFlip i x).1 q = bAct i q (x.1 q) := by
  cases q <;> rfl

theorem b_agree (i : ι) (x : Basis ι) : agreeOff (bSupport i) x.1 (bFlip i x).1 := by
  intro q hq
  cases q with
  | inl j => rfl
  | inr p =>
    have h : p.val.1 ≠ i := fun he => hq ((edge_mem i p).mpr (Or.inl he.symm))
    rw [bFlip_apply]
    simp [bAct, h]

omit [Fintype ι] in
theorem c_agree (i : ι) (x : Basis ι) : agreeOff (cSupport i) x.1 (cFlip i x).1 := by
  intro q hq
  have h : q ≠ .inl i := by simpa [cSupport] using hq
  simp [cFlip, h]

def bLocalWeight (i : ι) (v : ↥(bSupport i) → Bool) : ℂ :=
  zBit (v ⟨.inl i, (private_mem i i).mpr rfl⟩) *
    ∏ j, if h : j < i then
      zBit (v ⟨.inr ⟨(j, i), h⟩, (edge_mem _ _).mpr (Or.inr rfl)⟩)
    else 1

def bLocalFlip (i : ι) (v : ↥(bSupport i) → Bool) : ↥(bSupport i) → Bool :=
  fun q => bAct i q.val (v q)

theorem bLocalFlip_cut (i : ι) (x : Basis ι) :
    bLocalFlip i (cut (bSupport i) x.1) = cut (bSupport i) (bFlip i x).1 := by
  funext q
  exact (bFlip_apply i x q.val).symm

theorem B_local (i : ι) : BatteryOn (bSupport i) (B i) := by
  refine ⟨signed (bLocalFlip i) (bLocalWeight i), ?_⟩
  intro x y
  rw [B, signed_apply, signed_apply, bLocalFlip_cut]
  have hw : bLocalWeight i (cut (bSupport i) x.1) = bWeight i x := rfl
  rw [hw]
  by_cases h : agreeOff (bSupport i) x.1 y.1 ∧ x.2 = y.2
  · rw [if_pos h]
    have he : cut (bSupport i) y.1 = cut (bSupport i) (bFlip i x).1 ↔ y = bFlip i x := by
      have hoff : agreeOff (bSupport i) y.1 (bFlip i x).1 :=
        fun q hq => (h.1 q hq).symm.trans (b_agree i x q hq)
      rw [cut_eq_iff hoff]
      exact ⟨fun hc => Prod.ext hc h.2.symm, fun hy => congrArg Prod.fst hy⟩
    simp only [he]
  · have hy : y ≠ bFlip i x := by
      rintro rfl
      exact h ⟨b_agree i x, rfl⟩
    rw [if_neg h, if_neg hy]

def cLocalFlip (i : ι) (v : (↥(cSupport i) → Bool) × Aux ι) :
    (↥(cSupport i) → Bool) × Aux ι :=
  (fun q => !(v.1 q), toggle i v.2)

omit [Fintype ι] in
theorem cLocalFlip_cut (i : ι) (x : Basis ι) :
    cLocalFlip i (cut (cSupport i) x.1, x.2) =
      (cut (cSupport i) (cFlip i x).1, (cFlip i x).2) := by
  apply Prod.ext
  · funext q
    have h : q.val = .inl i :=
      Finset.mem_singleton.mp (show q.val ∈ ({Sum.inl i} : Finset (Site ι)) from q.property)
    simp [cLocalFlip, cut, cFlip, h]
  · rfl

theorem C_local (i : ι) : ChargerOn (cSupport i) (C i) := by
  refine ⟨signed (cLocalFlip i) (fun v => zEdges i v.2), ?_⟩
  intro x y
  rw [C, signed_apply, signed_apply, cLocalFlip_cut]
  by_cases h : agreeOff (cSupport i) x.1 y.1
  · rw [if_pos h]
    have hoff : agreeOff (cSupport i) y.1 (cFlip i x).1 :=
      fun q hq => (h q hq).symm.trans (c_agree i x q hq)
    have he : (cut (cSupport i) y.1, y.2) =
        (cut (cSupport i) (cFlip i x).1, (cFlip i x).2) ↔ y = cFlip i x := by
      rw [Prod.mk.injEq, cut_eq_iff hoff]
      exact Prod.ext_iff.symm
    simp only [he, cWeight]
  · have hy : y ≠ cFlip i x := by
      rintro rfl
      exact h (c_agree i x)
    rw [if_neg h, if_neg hy]

/-- The dedicated bit really is flipped, so the effective locality cannot be zero. -/
theorem C_needs_site (i : ι) (s : Finset (Site ι)) (hs : ChargerOn s (C i)) :
    cSupport i ⊆ s := by
  apply singleton_subset_iff.mpr
  by_contra hi
  obtain ⟨m, hm⟩ := hs
  let x : Basis ι := (fun _ => false, fun _ => false)
  have hoff : ¬ agreeOff s x.1 (cFlip i x).1 := by
    intro h
    have he := h (.inl i) hi
    simp [x, cFlip] at he
  have he := hm x (cFlip i x)
  rw [C, signed_apply, if_pos rfl, if_neg hoff] at he
  have hsquare := zEdges_sq i x.2
  unfold cWeight at he
  rw [he, zero_mul] at hsquare
  exact zero_ne_one hsquare

/-- The native battery matrix before tensoring with the auxiliary identity. -/
abbrev Native (ι : Type) [LinearOrder ι] := Matrix (Bits ι) (Bits ι) ℂ

def nativeFlip (i : ι) (v : Bits ι) : Bits ι := (bFlip i (v, fun _ => false)).1
def nativeWeight (i : ι) (v : Bits ι) : ℂ := bWeight i (v, fun _ => false)
def nativeB (i : ι) : Native ι := signed (nativeFlip i) (nativeWeight i)

omit [Fintype ι] in
theorem nativeFlip_inv (i : ι) : Function.Involutive (nativeFlip i) := by
  intro v
  exact congrArg Prod.fst (bFlip_inv i (v, fun _ => false))

theorem nativeWeight_flip (i : ι) (v : Bits ι) :
    nativeWeight i (nativeFlip i v) = nativeWeight i v :=
  bWeight_bFlip i (v, fun _ => false)

theorem nativeB_star (i : ι) : star (nativeB i) = nativeB i := by
  apply signed_star _ _ (nativeFlip_inv i) (nativeWeight_flip i)
  intro v
  simp [nativeWeight, bWeight, mul_comm]

theorem nativeB_square (i : ι) : nativeB i * nativeB i = 1 := by
  apply signed_square _ _ (nativeFlip_inv i) (nativeWeight_flip i)
  intro v
  unfold nativeWeight bWeight
  rw [mul_mul_mul_comm, zBit_sq, zEdges_sq, one_mul]

theorem B_is_extension (i : ι) (x y : Basis ι) :
    B i x y = if x.2 = y.2 then nativeB i x.1 y.1 else 0 := by
  rw [B, nativeB, signed_apply, signed_apply]
  have he : y = bFlip i x ↔ y.1 = nativeFlip i x.1 ∧ y.2 = x.2 := Prod.ext_iff
  have hw : bWeight i x = nativeWeight i x.1 := rfl
  by_cases h : x.2 = y.2
  · simp [he, hw, h.symm]
  · simp [he, h, Ne.symm h]

theorem nativeB_local (i : ι) :
    ∃ m : Matrix (↥(bSupport i) → Bool) (↥(bSupport i) → Bool) ℂ, ∀ x y,
      nativeB i x y = if agreeOff (bSupport i) x y then
        m (cut (bSupport i) x) (cut (bSupport i) y) else 0 := by
  obtain ⟨m, hm⟩ := B_local i
  refine ⟨m, fun x y => ?_⟩
  have h := hm (x, fun _ => false) (y, fun _ => false)
  simpa [B_is_extension] using h

private def vac (ι : Type) [LinearOrder ι] : Basis ι :=
  (fun _ => false, fun _ => false)

private def mark (q : Site ι) : Basis ι :=
  (fun a => if a = q then true else false, fun _ => false)

private theorem vac_sign (i : ι) : bWeight i (vac ι) = 1 := by
  simp [bWeight, vac, zEdges, edgeZ, edges, zBit]

private theorem mark_private (i : ι) : bWeight i (mark (.inl i)) = -1 := by
  simp [bWeight, mark, zEdges, edgeZ, edges, zBit]

private theorem mark_incoming (i j : ι) (h : j < i) :
    bWeight i (mark (.inr ⟨(j, i), h⟩)) = -1 := by
  unfold bWeight zEdges
  rw [prod_eq_single j]
  · simp [mark, edgeZ, h, edges, zBit]
  · intro k _ hk
    by_cases hki : k < i <;> simp [edgeZ, hki, mark, edges, zBit, Subtype.ext_iff, hk]
  · simp

/-- Every named site is necessary. Outgoing edges are flipped. Changing the
input on either an incoming edge or the private qubit changes the sign. -/
theorem B_needs_sites (i : ι) (s : Finset (Site ι)) (hs : BatteryOn s (B i)) :
    bSupport i ⊆ s := by
  obtain ⟨m, hm⟩ := hs
  have entry (x : Basis ι) : agreeOff s x.1 (bFlip i x).1 ∧
      bWeight i x = m (cut s x.1) (cut s (bFlip i x).1) := by
    have he := hm x (bFlip i x)
    rw [B, signed_apply, if_pos rfl] at he
    by_cases h : agreeOff s x.1 (bFlip i x).1
    · exact ⟨h, by simpa [h] using he⟩
    · simp only [h, false_and, if_false] at he
      have hsq : bWeight i x * bWeight i x = 1 := by
        unfold bWeight
        rw [mul_mul_mul_comm, zBit_sq, zEdges_sq, one_mul]
      rw [he, zero_mul] at hsq
      exact False.elim (zero_ne_one hsq)
  have force (q : Site ι) (hq : bWeight i (mark q) = -1) : q ∈ s := by
    by_contra hm'
    have hcut : cut s (mark q).1 = cut s (vac ι).1 := by
      funext a
      have ha : a.val ≠ q := fun he => hm' (he ▸ a.property)
      simp [cut, mark, vac, ha]
    have hflip : cut s (bFlip i (mark q)).1 = cut s (bFlip i (vac ι)).1 := by
      funext a
      unfold cut
      rw [bFlip_apply, bFlip_apply]
      exact congrArg (bAct i a.val) (congrFun hcut a)
    have he := (entry (mark q)).2
    rw [hq, hcut, hflip, ← (entry (vac ι)).2, vac_sign] at he
    norm_num at he
  intro q hq
  cases q with
  | inl j =>
    have h := (private_mem i j).mp hq
    subst j
    exact force _ (mark_private i)
  | inr p =>
    rcases p with ⟨⟨a, b⟩, hab⟩
    change a < b at hab
    rw [edge_mem] at hq
    change i = a ∨ i = b at hq
    rcases hq with ha | hb
    · subst i
      by_contra h
      have he := (entry (vac ι)).1 _ h
      simp [vac, bFlip, toggle, edges] at he
    · subst i
      exact force _ (mark_incoming b a hab)

end Battery.Witness
