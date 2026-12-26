import CQC.TileWeights
import CQC.GramPacked

/-! The bits of a vertex weight are interpreted on the original
10^11 grid. A signed triple uses a separate sign bit for the
off-diagonal entry. Missing atoms have three zero fields. -/
namespace CQC.Cover.Boxes.Recorded
open CQC.Cover.Packed

def magnitude (p i : ℕ) := word 42 p i
def negative (p : ℕ) : Bool := decide (word 1 p 126 = 1)
def fits (p : ℕ) : Bool :=
  decide (magnitude p 1 ^ 2 ≤ magnitude p 0*magnitude p 2)

def checked (p : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => fits (word 128 p n) && checked p n

theorem each {p n : ℕ} (h : checked p n = true) (i : ℕ) (hi : i < n) :
    fits (word 128 p i) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [checked,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he|he
    · subst i; exact h.1
    exact ih h.2 he

noncomputable section

def readWeight (p : ℕ) : Weight :=
  ⟨(magnitude p 0:ℝ)/100000000000,
   (if negative p then -(magnitude p 1:ℝ) else (magnitude p 1:ℝ))/100000000000,
   (magnitude p 2:ℝ)/100000000000⟩

def unsigned (p i : ℕ) :=
  (word 64 p i : ℝ)/100000000000

theorem valid {p : ℕ} (h : fits p = true) : (readWeight p).Valid := by
  rw [fits,decide_eq_true_eq] at h
  have he : (magnitude p 1:ℝ)^2 ≤ (magnitude p 0:ℝ)*magnitude p 2 := by exact_mod_cast h
  simp only [Weight.Valid,readWeight]
  refine ⟨by positivity,by positivity,?_⟩
  rw [div_pow,div_mul_div_comm,← sq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  split
  · rwa [neg_sq]
  exact he

theorem unsigned_ok (p i : ℕ) : 0 ≤ unsigned p i := by unfold unsigned; positivity

/-- Four consecutive entries of the packed word are the lower-left,
upper-left, lower-right and upper-right corner, in that order. -/
def scalar (p i : ℕ) (u v : ℝ) := interpolate u v
  (unsigned p (4*i)) (unsigned p (4*i+1)) (unsigned p (4*i+2)) (unsigned p (4*i+3))

def triple (p i : ℕ) (u v : ℝ) := Weight.blend u v
  (readWeight (word 128 p (4*i))) (readWeight (word 128 p (4*i+1)))
  (readWeight (word 128 p (4*i+2))) (readWeight (word 128 p (4*i+3)))

theorem scalar_ok (p i : ℕ) {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hv : v ∈ Set.Icc (0:ℝ) 1) : 0 ≤ scalar p i u v :=
  interpolate_ok hu hv (unsigned_ok _ _) (unsigned_ok _ _) (unsigned_ok _ _) (unsigned_ok _ _)

theorem triple_ok {p i n : ℕ} (h : checked p (4*n) = true) (hi : i < n) {u v : ℝ}
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    (triple p i u v).Valid :=
  Weight.Valid.blend (valid (each h _ (by omega))) (valid (each h _ (by omega)))
    (valid (each h _ (by omega))) (valid (each h _ (by omega))) hu hv

end
end CQC.Cover.Boxes.Recorded
