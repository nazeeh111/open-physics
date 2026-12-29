import InitialPower

/-! A common eigenvector construction using only anticommutation and projection. -/

noncomputable section
open scoped ComplexConjugate
open Finset
namespace InitialPower

variable {m : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

private def Keeps (A : Fin m → E →ₗ[ℂ] E) (i j : Fin m) (x u : E) : Prop :=
  ∀ k l, k ≠ i → k ≠ j → l ≠ i → l ≠ j → ∀ s : ℂ,
    A k x = s • A l x → A k u = s • A l u

private def project (A : Fin m → E →ₗ[ℂ] E) (i j : Fin m) (s : ℂ) (x : E) : E :=
  x + s • A i (A j x)

private theorem keeps_project {A : Fin m → E →ₗ[ℂ] E} (h : Clifford A) (i j : Fin m)
    (s : ℂ) (x : E) : Keeps A i j x (project A i j s x) := by
  have hk (k : Fin m) (hki : k ≠ i) (hkj : k ≠ j) :
      A k (A i (A j x)) = A i (A j (A k x)) := by
    rw [h.anti k i hki, h.anti k j hkj, map_neg, neg_neg]
  intro k l hki hkj hli hlj r hr
  unfold project
  rw [map_add, map_add, map_smul, map_smul, hk k hki hkj, hk l hli hlj, hr,
    map_smul, map_smul, smul_add, smul_comm s r]

private theorem phase_project {A : Fin m → E →ₗ[ℂ] E} (h : Clifford A)
    (i j : Fin m) (hij : i ≠ j) (s : ℂ) (hs : s = Complex.I ∨ s = -Complex.I) (x : E) :
    A i (project A i j s x) = s • A j (project A i j s x) := by
  have hs' : s * s = -1 := by rcases hs with rfl | rfl <;> simp
  unfold project
  rw [map_add, map_add, map_smul, map_smul, h.square, h.anti j i hij.symm, h.square,
    smul_add, smul_smul, hs', neg_one_smul, neg_neg, add_comm]

private theorem choose_phase {A : Fin m → E →ₗ[ℂ] E} (h : Clifford A)
    (W : Submodule ℂ E) (hw : ∀ i j x, x ∈ W → A i (A j x) ∈ W)
    (i j : Fin m) (hij : i ≠ j) (x : E) (hx : x ∈ W) (hn : x ≠ 0) :
    ∃ s : ℂ, ∃ u ∈ W, u ≠ 0 ∧ (s = Complex.I ∨ s = -Complex.I) ∧
      A i u = s • A j u ∧ Keeps A i j x u := by
  by_cases hz : project A i j Complex.I x = 0
  · refine ⟨-Complex.I, x, hx, hn, Or.inr rfl, ?_, fun _ _ _ _ _ _ _ h' => h'⟩
    have he := congrArg (A i) hz
    unfold project at he
    rw [map_add, map_smul, h.square, map_zero] at he
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left he
  · exact ⟨Complex.I, _, W.add_mem hx (W.smul_mem _ (hw i j x hx)), hz, Or.inl rfl,
      phase_project h i j hij _ (Or.inl rfl) x, keeps_project h i j _ x⟩

private theorem force_phase {A : Fin m → E →ₗ[ℂ] E} (h : Clifford A)
    (i j : Fin m) (hij : i ≠ j) (s : ℂ) (hs : s = Complex.I ∨ s = -Complex.I) (x : E)
    (hn : x ≠ 0) :
    ∃ u ≠ 0, A i u = s • A j u ∧ Keeps A i j x u := by
  by_cases hz : project A i j s x = 0
  · refine ⟨A i x, ?_, ?_, ?_⟩
    · intro hh
      apply hn
      rw [← h.square i x, hh, map_zero]
    · rw [h.square, h.anti j i hij.symm, smul_neg]
      exact eq_neg_of_add_eq_zero_left hz
    · intro k l hki _ hli _ r hr
      rw [h.anti k i hki, h.anti l i hli, hr, map_smul, smul_neg]
  · exact ⟨_, hz, phase_project h i j hij s hs x, keeps_project h i j s x⟩

/-- Given a nonzero battery subspace invariant under all pairs, it is
possible to impose opposite phases successively on any set of left endpoints. -/
theorem select_pairs {A : Fin m → E →ₗ[ℂ] E} {G : Fin m → F →ₗ[ℂ] F}
    (hA : Clifford A) (hG : Clifford G)
    (W : Submodule ℂ E) (hw : ∀ i j x, x ∈ W → A i (A j x) ∈ W)
    (x₀ : E) (hx₀ : x₀ ∈ W) (hn₀ : x₀ ≠ 0) (y₀ : F) (hy₀ : y₀ ≠ 0)
    (S : Finset (Fin m)) (hs : ∀ i ∈ S, i < i.rev) :
    ∃ x ∈ W, x ≠ 0 ∧ ∃ y ≠ 0, ∀ i ∈ S, ∃ s : ℂ, (s = Complex.I ∨ s = -Complex.I) ∧
      A i x = s • A i.rev x ∧ G i y = conj s • G i.rev y := by
  induction S using Finset.induction_on with
  | empty => exact ⟨_, hx₀, hn₀, _, hy₀, by simp⟩
  | @insert i S hi ih =>
    have hlt := hs i (mem_insert_self i S)
    obtain ⟨x, hx, hn, y, hy, hxy⟩ := ih (fun k hk => hs k (mem_insert_of_mem hk))
    obtain ⟨s, u, hu, hnu, hphase, hpu, hku⟩ :=
      choose_phase hA W hw i i.rev hlt.ne x hx hn
    have hcs : conj s = Complex.I ∨ conj s = -Complex.I := by
      rcases hphase with rfl | rfl <;> simp
    obtain ⟨v, hv, hpv, hkv⟩ := force_phase hG i i.rev hlt.ne (conj s) hcs y hy
    refine ⟨u, hu, hnu, v, hv, ?_⟩
    intro k hk
    rcases mem_insert.mp hk with rfl | hk'
    · exact ⟨s, hphase, hpu, hpv⟩
    have hklt := hs k hk
    have hki : k ≠ i := by rintro rfl; contradiction
    have hkr : k ≠ i.rev := by
      intro hh
      rw [hh, Fin.rev_rev] at hklt
      exact (not_lt.mpr hlt.le) hklt
    have hri : k.rev ≠ i := by
      intro hh
      apply hkr
      rw [← hh, Fin.rev_rev]
    have hrr : k.rev ≠ i.rev := by
      intro hh
      apply hki
      simpa using congrArg Fin.rev hh
    obtain ⟨r, hr, hax, hgy⟩ := hxy k hk'
    exact ⟨r, hr, hku k k.rev hki hkr hri hrr r hax, hkv k k.rev hki hkr hri hrr _ hgy⟩

end InitialPower
