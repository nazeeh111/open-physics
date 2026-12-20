import MQSP.Peak

/-!
The last signal may be hidden by cancellations. In a non-shortenable row
the last nonzero block controls a coefficient ratio. This only uses one
lexicographic maximum and tries both signs, unlike the greedy face test.
-/
noncomputable section
namespace MQSP
open ComplexConjugate
open scoped Classical

variable {m n k : ℕ} {r : Row m} {u : ℂ} {v : Lattice m}

inductive Normal : ℕ → Row m → Prop
  | start (z : ℂ) (h : unitPhase z) : Normal 0 (scalar z, 0)
  | short {t : ℕ} {s : Row m} (h : legal t s) : Normal (t+2) s
  | last {t b : ℕ} {s : Row m} {w : Lattice m} {z : ℂ}
      (h : legal t s) (hr : ready s) (p : Path (b+1) w) (hw : w ≠ 0)
      (hz : unitPhase z) : Normal (t+(b+1)) (turn z (push w s))

theorem axis_ne_zero (j : Fin m) : axis j ≠ 0 := by
  intro h
  have := congrFun h j
  simp [axis] at this

theorem ready.next (hr : ready r) (h : legal n r) (j : Fin m) (hu : unitPhase u) :
    Normal (n+1) (turn u (push (axis j) r)) := by
  have p : Path 1 (axis j) := by simpa using (Path.fwd Path.nil j)
  exact Normal.last h hr p (axis_ne_zero j) hu

theorem normal_merge (h : legal n r) (hr : ready r) (p : Path (k+2) v)
    (hu : unitPhase u) (j : Fin m) :
    Normal (n+k+2) (turn u (push v r)) := by
  by_cases hv : v = 0
  · subst v
    have hpar := p.parity
    simp only [Pi.zero_apply, Finset.sum_const_zero] at hpar
    have hk : 2*(k/2) = k := by omega
    have q := (h.phase u hu).pad_more j (k/2)
    rw [hk] at q
    rw [push_zero]
    exact Normal.short q
  · rw [Nat.add_assoc]
    exact Normal.last h hr p hv hu

theorem Normal.next (hn : Normal n r) (h : legal n r) (j : Fin m) (hu : unitPhase u) :
    Normal (n+1) (turn u (push (axis j) r)) := by
  cases hn with
  | start z hz => exact (single_ready hz).next h j hu
  | short hh => exact Normal.short (hh.step j u hu)
  | @last t b s w z hs hr p hw hz =>
    by_cases h₁ : conj z = z
    · rw [push_real _ _ h₁, push_push, turn_turn]
      exact normal_merge hs hr (p.fwd j) (hz.mul hu) j
    by_cases h₂ : conj z = -z
    · rw [push_imag _ _ h₂, push_push, turn_turn]
      exact normal_merge hs hr (p.bwd j) (hz.mul hu) j
    exact ((hr.peak_push hw).ready_turn h₁ h₂).next h j hu

theorem legal.normal (h : legal n r) : Normal n r := by
  rcases r with ⟨P,Q⟩
  change Word n P Q at h
  induction h with
  | start z hz => exact Normal.start z hz
  | append h j z hz ih =>
    have h' := ih.next h j hz
    rw [gate_row] at h'
    exact h'

theorem detects.flip (hd : detects r u) : detects r ((-Complex.I)*u) := by
  have he : ((-Complex.I)*u)^2 = -(u^2) := by
    rw [mul_pow, neg_sq, sq Complex.I, Complex.I_mul_I, neg_one_mul]
  obtain ⟨w, hw, h⟩ := hd
  refine ⟨w, hw, ?_⟩
  rw [he, neg_neg]
  exact h.symm

def peel (j : Fin m) (z : ℂ) (s : Row m) := push (-axis j) (turn (conj z) s)

theorem peel_turn (j : Fin m) (hu : unitPhase u) (s : Row m) :
    peel j u (turn u (push (axis j) s)) = s := by
  rw [peel, turn_cancel hu, push_push, add_neg_cancel, push_zero]

theorem turn_peel (j : Fin m) (hu : unitPhase u) (s : Row m) :
    turn u (push (axis j) (peel j u s)) = s := by
  rw [peel, push_push, neg_add_cancel, push_zero, turn_turn, mul_comm (conj u),
    show u * conj u = 1 from hu, turn_one]

theorem last_detected (h : legal n r) (hr : ready r) (p : Path (k+1) v)
    (hv : v ≠ 0) (hu : unitPhase u) :
    ∃ (j : Fin m) (z : ℂ), unitPhase z ∧ detects (turn u (push v r)) z ∧
      legal (n+k) (peel j z (turn u (push v r))) := by
  have hd := (hr.peak_push hv).detects_turn hu
  cases p with
  | fwd a j =>
    refine ⟨j, u, hu, hd, ?_⟩
    rw [← push_push, peel_turn j hu]
    exact a.use h
  | @bwd _ w a j =>
    have hi : unitPhase (-Complex.I) := by simpa only [Complex.conj_I] using i_phase.bar
    have hz := hi.mul hu
    refine ⟨j, -Complex.I*u, hz, hd.flip, ?_⟩
    have he : turn (-Complex.I*u) (push (axis j) (turn Complex.I (push w r))) =
        turn u (push (w + -axis j) r) := by
      rw [push_imag _ _ Complex.conj_I, push_push, turn_turn, ← mul_assoc, mul_neg,
        Complex.I_mul_I, neg_neg, one_mul]
    rw [← he, peel_turn j hz]
    exact (a.use h).phase _ i_phase

theorem legal.reduction (h : legal (n+1) r) :
    (0 < n ∧ legal (n-1) r) ∨
    ∃ (j : Fin m) (z : ℂ), unitPhase z ∧ detects r z ∧ legal n (peel j z r) := by
  cases h.normal with
  | short hs => exact Or.inl ⟨Nat.succ_pos _, hs⟩
  | last hs hr p hw hz => exact Or.inr (last_detected hs hr p hw hz)

end MQSP
