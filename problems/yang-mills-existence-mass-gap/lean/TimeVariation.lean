import Mathlib.Data.List.Chain
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Lifted time coordinates and an ordered even/temporal/odd sweep path. -/
namespace TimeVariation

/-- Total real variation along a list, including the step from its start. -/
noncomputable def variation (start : ℝ) : List ℝ → ℝ
  | [] => 0
  | h :: tail => |start - h| + variation h tail

/-- Edgewise domination bounds the time displacement along the entire path. -/
theorem endpoint_le_variation {V : Type*} (time height : V → ℝ) (start : V)
    (path : List V)
    (edges : List.Chain (fun u v => |time u - time v| ≤ |height u - height v|) start path) :
    |time start - time (path.getLastD start)| ≤ variation (height start) (path.map height) := by
  induction path generalizing start with
  | nil => simp [variation]
  | cons a tail ih =>
    rw [List.getLastD_cons]
    exact (abs_sub_le _ (time a) _).trans
      (add_le_add (List.chain_cons.mp edges).1 (ih a (List.chain_cons.mp edges).2))

private theorem change_start (x y : ℝ) (l : List ℝ) :
    variation x l ≤ |x - y| + variation y l := by
  cases l with
  | nil => simp [variation]
  | cons a tail =>
    simp only [variation]
    linarith [abs_sub_le x y a]

/-- Removing stages in time order cannot increase the height variation. -/
theorem sublist_variation {small large : List ℝ} (ordered : small.Sublist large) (x : ℝ) :
    variation x small ≤ variation x large := by
  induction ordered generalizing x with
  | slnil => rfl
  | cons a _ ih => exact (change_start x a _).trans (add_le_add_left (ih a) _)
  | cons₂ a _ ih => exact add_le_add_left (ih a) _

/-- Nonempty repeated copies of each stage allow arbitrary numbers of
same-height color moves before changing stage. -/
def expand (copies : ℕ) : List ℝ → List ℝ
  | [] => []
  | h :: tail => List.replicate (copies + 1) h ++ expand copies tail

private theorem repeated_height (x h : ℝ) (copies : ℕ) (tail : List ℝ) :
    variation x (List.replicate (copies + 1) h ++ tail) = |x - h| + variation h tail := by
  induction copies generalizing x with
  | zero => simp [List.replicate_succ, variation]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, variation, ih]
    simp

theorem expand_variation (copies : ℕ) (l : List ℝ) (x : ℝ) :
    variation x (expand copies l) = variation x l := by
  induction l generalizing x with
  | nil => rfl
  | cons a tail ih => rw [expand, repeated_height, ih, variation]

noncomputable def schedule : ℕ → List ℝ
  | 0 => []
  | n + 1 => [0, 1 / 2, 1, 1, 1 / 2, 0] ++ schedule n

theorem schedule_variation (n : ℕ) : variation 0 (schedule n) = 2 * (n : ℝ) := by
  induction n with
  | zero => simp [schedule, variation]
  | succ n ih =>
    norm_num [schedule, variation, ih, Nat.cast_succ]
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith

/-- A path whose heights occur in the scheduled order travels at most two
time steps per palindrome. The bound allows omitted stages and repeated
same-height moves. -/
theorem ordered_displacement {V : Type*} (time height : V → ℝ) (start : V)
    (path : List V) (n copies : ℕ)
    (edges : List.Chain (fun u v => |time u - time v| ≤ |height u - height v|) start path)
    (ordered : ((start :: path).map height).Sublist (expand copies (schedule n))) :
    |time start - time (path.getLastD start)| ≤ 2 * (n : ℝ) := by
  have h := sublist_variation ordered 0
  rw [expand_variation, schedule_variation] at h
  change |0 - height start| + variation (height start) (path.map height) ≤ _ at h
  linarith [endpoint_le_variation time height start path edges, abs_nonneg (0 - height start)]

/-- A terminal neighbor lying at most one time step from the last updated
link adds at most one step to the displacement. -/
theorem terminal_displacement {V : Type*} (time height : V → ℝ) (start terminal : V)
    (path : List V) (n copies : ℕ)
    (edges : List.Chain (fun u v => |time u - time v| ≤ |height u - height v|) start path)
    (ordered : ((start :: path).map height).Sublist (expand copies (schedule n)))
    (last_edge : |time (path.getLastD start) - time terminal| ≤ 1) :
    |time start - time terminal| ≤ 2 * (n : ℝ) + 1 := by
  exact (abs_sub_le _ (time (path.getLastD start)) _).trans
    (add_le_add (ordered_displacement time height start path n copies edges ordered) last_edge)

#print axioms endpoint_le_variation
#print axioms sublist_variation
#print axioms expand_variation
#print axioms schedule_variation
#print axioms ordered_displacement
#print axioms terminal_displacement
end TimeVariation
