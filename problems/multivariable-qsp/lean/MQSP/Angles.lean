import MQSP.Matrix

/-! Real angle parameters and evaluation at the identity signal. -/
noncomputable section
namespace MQSP
open ComplexConjugate
open scoped Classical

variable {m n : ℕ}

def phase (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

theorem phase_unit (t : ℝ) : unitPhase (phase t) := by
  unfold unitPhase phase
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

inductive Angles (m : ℕ)
  | start : ℝ → Angles m
  | append : Angles m → Fin m → ℝ → Angles m

/-- Replace each real parameter by its point on the unit circle. -/
def Angles.word : Angles m → Circuit m
  | .start t => .start (phase t)
  | .append a j t => .append a.word j (phase t)

theorem Angles.valid (a : Angles m) : a.word.valid := by
  induction a with
  | start t => exact phase_unit t
  | append _ _ t ih => exact ⟨ih, phase_unit t⟩

theorem Circuit.angles {c : Circuit m} (h : c.valid) : ∃ a : Angles m, a.word = c := by
  induction c with
  | start z =>
    obtain ⟨t,he⟩ := unitPhase.angle h
    exact ⟨.start t, by rw [he]; rfl⟩
  | append c j z ih =>
    obtain ⟨t,he⟩ := unitPhase.angle h.2
    obtain ⟨a,ha⟩ := ih h.1
    exact ⟨.append a j t, by rw [Angles.word, ha, he]; rfl⟩

/-- Projection theorem in the real-angle convention with an explicit m ≥ 2.
Only the arbitrary coordinate for two-step padding is selected using hm. -/
theorem real_synthesis (hm : 2 ≤ m) (n : ℕ) (P : Laurent m) :
    (recover (⟨0, by omega⟩ : Fin m) n P).Nonempty ↔
      ∃ a : Angles m, a.word.steps = n ∧ a.word.matrix 0 0 = P := by
  rw [synthesis]
  constructor
  · rintro ⟨c,hc,he,hp⟩
    obtain ⟨a,rfl⟩ := Circuit.angles hc
    exact ⟨a,he,hp⟩
  · rintro ⟨a,he,hp⟩
    exact ⟨a.word,a.valid,he,hp⟩

theorem recover_all_classes (j₀ : Fin m) (n : ℕ) (P Q : Laurent m) :
    Word n P Q ↔ ∃ c ∈ recover j₀ n P, ∃ z, unitPhase z ∧ Q = scalar z * c.row.2 := by
  constructor
  · intro h
    obtain ⟨B, hb, hw, z, hz, he⟩ := (all_partners P Q).mp h
    obtain ⟨c,hc⟩ := search_complete j₀ n (P,B) hw
    obtain ⟨_,_,hr⟩ := search_sound j₀ n (P,B) c hc
    exact ⟨c, Finset.mem_biUnion.mpr ⟨B, hb, hc⟩, z, hz, by rw [hr]; exact he⟩
  · rintro ⟨c,hc,z,hz,rfl⟩
    obtain ⟨hv,hn,hp,_⟩ := recover_sound j₀ n P c hc
    have h : Word c.steps c.row.1 c.row.2 := Circuit.valid_legal hv
    rw [hn,hp] at h
    exact h.rotate z hz

/-- Evaluation at a₁ = ... = aₘ = 1. -/
def endpoint : Laurent m →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id ℂ)
    (1 : Multiplicative (Lattice m) →* ℂ) (fun _ _ => Commute.all _ _)

@[simp] theorem endpoint_single (v : Lattice m) (z : ℂ) :
    endpoint (AddMonoidAlgebra.single v z) = z := by
  change AddMonoidAlgebra.liftNC (RingHom.id ℂ).toAddMonoidHom
    ⇑(1 : Multiplicative (Lattice m) →* ℂ) (AddMonoidAlgebra.single v z) = z
  rw [AddMonoidAlgebra.liftNC_single]
  exact mul_one _

theorem Word.endpoint {P Q : Laurent m} (h : Word n P Q) :
    unitPhase (MQSP.endpoint P) ∧ MQSP.endpoint Q = 0 := by
  induction h with
  | start z hz => simpa [scalar] using hz
  | append h j z hz ih =>
    have hd : MQSP.endpoint (diag j) = 1 := by
      simp only [diag, scalar, pos, neg, map_mul, map_add, endpoint_single]
      norm_num
    have ho : MQSP.endpoint (off j) = 0 := by
      simp [off, scalar, pos, neg]
    simpa [lstep, rstep, scalar, hd, ho, ih.2] using hz.mul ih.1

theorem zero_impossible (j₀ : Fin m) (n : ℕ) :
    recover j₀ n (0 : Laurent m) = ∅ := by
  by_contra h
  obtain ⟨_, hw⟩ := (recover_iff j₀ n 0).mp (Finset.nonempty_iff_ne_empty.mpr h)
  exact hw.endpoint.1.ne_zero (map_zero _)

end MQSP
