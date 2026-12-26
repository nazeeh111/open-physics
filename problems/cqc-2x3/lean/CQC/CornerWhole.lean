import CQC.CornerLayout
import CQC.TileRead

/-! Consequences of the four integer tests, uniformly over the
closed rectangle. The matrix statements are for the interpolated
data before normalization by the corresponding positive height. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded
open CQC.Cover.MomentBlock CQC.Cover.MomentBlock.Corner

variable {r : Entry} {u v : ℝ}

def sampleReal (bank n i : ℕ) := (sample bank n i : ℝ)/100000000000

theorem at_param_eq (r : Entry) (u v : ℝ) :
    r.atParam u v = fun i =>
      join u (join v (sampleReal r.params 0 i) (sampleReal r.params 1 i))
             (join v (sampleReal r.params 2 i) (sampleReal r.params 3 i)) := by
  funext i
  rw [Entry.atParam,interpolate_join]
  rfl

theorem uniform (m : Mode) (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ n, n < 4 → both (m.table 100000000000 (sample r.params n)) = true) :
    Raw (m.table 1 (r.atParam u v)) := by
  have hi (n : ℕ) (hn : n < 4) : Raw (m.table 1 (sampleReal r.params n)) := by
    simpa only [sampleReal,Int.cast_ofNat] using
      Mode.verified (r := m) (d := 100000000000) (by decide) (h n hn)
  rw [at_param_eq]
  exact Mode.combine (Mode.combine (hi 0 (by decide)) (hi 1 (by decide)) hv)
    (Mode.combine (hi 2 (by decide)) (hi 3 (by decide)) hv) hu

theorem nonnegative (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) (i : ℕ)
    (h : ∀ n, n < 4 → 0 ≤ sample r.params n i) : 0 ≤ r.atParam u v i := by
  have hi (n : ℕ) (hn : n < 4) : 0 ≤ sampleReal r.params n i :=
    div_nonneg (by exact_mod_cast h n hn) (by norm_num)
  rw [at_param_eq]
  exact join_nonneg hu (join_nonneg hv (hi 0 (by decide)) (hi 1 (by decide)))
    (join_nonneg hv (hi 2 (by decide)) (hi 3 (by decide)))

theorem positive (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) (i : ℕ)
    (h : ∀ n, n < 4 → 0 < sample r.params n i) : 0 < r.atParam u v i := by
  have hi (n : ℕ) (hn : n < 4) : 0 < sampleReal r.params n i :=
    div_pos (by exact_mod_cast h n hn) (by norm_num)
  rw [at_param_eq]
  exact join_pos hu (join_pos hv (hi 0 (by decide)) (hi 1 (by decide)))
    (join_pos hv (hi 2 (by decide)) (hi 3 (by decide)))

structure BBase (p : Params) : Prop where
  forward : Raw (boundedMoment p (p 0) 6)
  reverse : Raw (boundedMoment p (2-p 0) 30)
  a : 0 ≤ p 2
  f : 0 ≤ p 3
  d : 0 ≤ p 4
  e : 0 ≤ p 5

structure TBase (p : Params) : Prop where
  reverse : Raw (tailMoment p)
  credit : 0 ≤ p 1
  beta : 0 ≤ p 2
  localizing : 0 ≤ p 3

structure UBase (p : Params) : Prop where
  reverse : Raw (secondMoment p)
  weight : 0 < p 0
  pivot : 0 ≤ p 3
  correction : 0 ≤ p 4
  beta : 0 ≤ p 6
  localizing : 0 ≤ p 7

theorem base_bounded (ok : corners r = true) (hk : r.kind = .bounded)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    BBase (r.atParam u v) := by
  rw [corners,hk] at ok
  have h := Mode.each ok
  simp only [cornerCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  have ha := uniform (r := r) .left hu hv fun n hn => (h n hn).1.1
  have hb := uniform (r := r) .right hu hv fun n hn => (h n hn).1.2
  rw [Mode.table,Mode.height,mul_one] at hb
  exact ⟨ha,hb,nonnegative hu hv 2 (fun n hn => (h n hn).2.1),
    nonnegative hu hv 3 (fun n hn => (h n hn).2.2.1),
    nonnegative hu hv 4 (fun n hn => (h n hn).2.2.2.1),
    nonnegative hu hv 5 (fun n hn => (h n hn).2.2.2.2)⟩

theorem base_tail (ok : corners r = true) (hk : r.kind = .tail)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    TBase (r.atParam u v) := by
  rw [corners,hk] at ok
  have h := Mode.each ok
  simp only [cornerCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨uniform (r := r) .tail hu hv (fun n hn => (h n hn).1),
    nonnegative hu hv 1 (fun n hn => (h n hn).2.1),
    nonnegative hu hv 2 (fun n hn => (h n hn).2.2.1),
    nonnegative hu hv 3 (fun n hn => (h n hn).2.2.2)⟩

theorem base_unrestricted (ok : corners r = true) (hk : r.kind = .unrestricted)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    UBase (r.atParam u v) := by
  rw [corners,hk] at ok
  have h := Mode.each ok
  simp only [cornerCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  have hb := uniform (r := r) .reverse hu hv fun n hn => (h n hn).1
  rw [Mode.table,Mode.height,mul_one] at hb
  exact ⟨hb,positive hu hv 0 (fun n hn => (h n hn).2.1),
    nonnegative hu hv 3 (fun n hn => (h n hn).2.2.1),
    nonnegative hu hv 4 (fun n hn => (h n hn).2.2.2.1),
    nonnegative hu hv 6 (fun n hn => (h n hn).2.2.2.2.1),
    nonnegative hu hv 7 (fun n hn => (h n hn).2.2.2.2.2)⟩

end CQC.Cover.Boxes.Recorded
