import PQSP.Pivot

/-! Simultaneous rounding for all cells of a finite nested sequence of partitions. -/
noncomputable section
open Finset
namespace PQSP
variable {ι κ : Type*} [Fintype ι] [DecidableEq κ] {d : ℕ}

def cell (tag : ι → κ) (u : κ) : Finset ι := univ.filter fun i => tag i = u

@[simp] theorem mem_cell {tag : ι → κ} {u : κ} {i : ι} :
    i ∈ cell tag u ↔ tag i = u := by simp [cell]

def Match (s : Finset ι) (φ : ι → Fin d → ℝ) (a b : ι → ℝ) : Prop :=
  ∀ j, ∑ i ∈ s, b i * φ i j = ∑ i ∈ s, a i * φ i j

/-- Real tests in the linear span of the features, characterized by annihilation. -/
def Fits (φ : ι → Fin d → ℝ) (f : ι → ℝ) : Prop :=
  ∀ (s : Finset ι) (a b : ι → ℝ), Match s φ a b →
    ∑ i ∈ s, b i * f i = ∑ i ∈ s, a i * f i

def Nested (T : ℕ → ι → κ) : Prop :=
  ∀ {l m : ℕ}, l ≤ m → ∀ {i j : ι}, T m i = T m j → T l i = T l j

def Snap (s : Finset ι) (φ : ι → Fin d → ℝ) (a c : ι → ℝ) : Prop :=
  ∃ b, UnitBox b ∧ Fixed b c ∧ Match s φ a b ∧ (active s b).card ≤ d

private theorem all_cells (tag : ι → κ) (φ : ι → Fin d → ℝ)
    (a : ι → ℝ) (ha : UnitBox a) :
    ∃ b, UnitBox b ∧ Fixed a b ∧ ∀ t, Match (cell tag t) φ a b ∧
      (active (cell tag t) b).card ≤ d := by
  classical
  choose v hv hf hc he using fun t => reduce (cell tag t) φ a ha
  let b := fun i => v (tag i) i
  refine ⟨b, fun i => hv (tag i) i, fun i h => hf (tag i) i h, ?_⟩
  intro t
  have eq : ∀ i ∈ cell tag t, b i = v t i := by
    intro i hi; simp [b, mem_cell.mp hi]
  constructor
  · intro j
    exact (sum_congr rfl fun i hi => congrArg (· * φ i j) (eq i hi)).trans (he t j)
  · have hh : active (cell tag t) b = active (cell tag t) (v t) :=
      filter_congr fun i hi => by rw [eq i hi]
    rw [hh]
    exact hc t

private theorem coarsen {tag : ι → κ} {φ : ι → Fin d → ℝ} {a b : ι → ℝ}
    (h : ∀ t, Match (cell tag t) φ a b ∧ (active (cell tag t) b).card ≤ d)
    (s : Finset ι) (hs : ∀ i ∈ s, ∀ j, tag i = tag j → j ∈ s) :
    Match s φ a b := by
  classical
  intro j
  have hi : ∀ i ∈ s, tag i ∈ s.image tag := fun i h => mem_image_of_mem tag h
  rw [← sum_fiberwise_of_maps_to hi (fun i => b i * φ i j),
    ← sum_fiberwise_of_maps_to hi (fun i => a i * φ i j)]
  refine sum_congr rfl ?_
  intro t ht
  obtain ⟨i, his, rfl⟩ := mem_image.mp ht
  have eq : s.filter (fun l => tag l = tag i) = cell tag (tag i) := by
    ext l; rw [mem_filter, mem_cell]
    exact ⟨And.right, fun h => ⟨hs i his l h.symm, h⟩⟩
  rw [eq]
  exact (h (tag i)).1 j

theorem layer_round (T : ℕ → ι → κ) (ht : Nested T) (φ : ι → Fin d → ℝ)
    (L : ℕ) (a : ι → ℝ) (ha : UnitBox a) :
    ∃ b, UnitBox b ∧ Fixed a b ∧ Match univ φ a b ∧
      ∀ l ≤ L, ∀ t, Snap (cell (T l) t) φ a b := by
  classical
  induction L generalizing a with
  | zero =>
    obtain ⟨b, hb, hf, hc⟩ := all_cells (T 0) φ a ha
    refine ⟨b, hb, hf, coarsen hc univ (by simp), ?_⟩
    rintro l hl t
    have h : l = 0 := by omega
    subst l
    exact ⟨b,hb,fun _ _ => rfl,hc t⟩
  | succ L ih =>
    obtain ⟨b, hb, hf, hc⟩ := all_cells (T (L+1)) φ a ha
    obtain ⟨c, hh, hg, he, hd⟩ := ih b hb
    refine ⟨c, hh, hf.trans hg, fun j => (he j).trans (coarsen hc univ (by simp) j), ?_⟩
    intro l hl t
    rcases eq_or_lt_of_le hl with h|h
    · subst l
      exact ⟨b,hb,hg,hc t⟩
    · obtain ⟨z,hz,fr,me,ca⟩ := hd l (by omega) t
      refine ⟨z, hz, fr, fun j => (me j).trans (coarsen hc _ ?_ j), ca⟩
      intro i hi r e
      exact mem_cell.mpr ((ht hl e).symm.trans (mem_cell.mp hi))

def label (s : Finset ι) [DecidableEq ι] (i : ι) : ℝ := if i ∈ s then 1 else 0

omit [Fintype ι] in
lemma label_box [DecidableEq ι] (s : Finset ι) : UnitBox (label s) := by
  intro i; unfold label; split <;> simp

@[simp] lemma label_sum [DecidableEq ι] (s : Finset ι) :
    ∑ i, label s i = s.card := by
  simp [label, ← sum_filter]

theorem finalize [DecidableEq ι] (a : ι → ℝ) (ha : UnitBox a)
    (m : ℕ) (hm : ∑ i, a i = m) :
    ∃ s : Finset ι, s.card = m ∧ Fixed a (label s) := by
  let o := univ.filter fun i => a i = 1
  let p := univ.filter fun i => a i ≠ 0
  have sub : o ⊆ p := by
    intro i hi
    simp only [o, mem_filter, mem_univ, true_and] at hi
    simp [p, hi]
  have hlo : (o.card : ℝ) ≤ m := by
    rw [← label_sum, ← hm]
    apply sum_le_sum
    intro i _
    by_cases h : a i = 1
    · simp [label, o, h]
    · simpa [label, o, h] using (ha i).1
  have hup : (m : ℝ) ≤ p.card := by
    rw [← label_sum, ← hm]
    apply sum_le_sum
    intro i _
    by_cases h : a i = 0
    · simp [label, p, h]
    · simpa [label, p, h] using (ha i).2
  have l : o.card ≤ m := by exact_mod_cast hlo
  have u : m ≤ p.card := by exact_mod_cast hup
  obtain ⟨s, ho, hp, hs⟩ := exists_subsuperset_card_eq sub l u
  refine ⟨s,hs,?_⟩
  intro i hi
  rcases hi with h|h
  · have hno : i ∉ s := fun he => (mem_filter.mp (hp he)).2 h
    simp [label, hno, h]
  · have hy : i ∈ s := ho (mem_filter.mpr ⟨mem_univ _, h⟩)
    simp [label, hy, h]

def Disc (s : Finset ι) (x f : ι → ℝ) := ∑ i ∈ s, x i * f i

omit [Fintype ι] in
theorem error_bound {a b : ι → ℝ} {φ : ι → Fin d → ℝ}
    {s : Finset ι} (hb : UnitBox b) (hs : Snap s φ a b)
    {f : ι → ℝ} (hf : Fits φ f) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, |f i| ≤ B) :
    |Disc s (fun i => b i-a i) f| ≤ d*B := by
  obtain ⟨c,hc,hfix,he,hc'⟩ := hs
  have eq : Disc s (fun i => b i-a i) f = ∑ i ∈ active s c, (b i-c i)*f i := by
    have sub : active s c ⊆ s := filter_subset _ _
    rw [sum_subset sub (fun i hi hn => ?_)]
    · simp only [Disc, sub_mul, sum_sub_distrib, hf s a c he]
    · have hh : c i = 0 ∨ c i = 1 := by
        by_contra hh
        push_neg at hh
        exact hn (mem_filter.mpr ⟨hi, by
          exact ⟨lt_of_le_of_ne (hc i).1 (Ne.symm hh.1), lt_of_le_of_ne (hc i).2 hh.2⟩⟩)
      rw [hfix i hh, sub_self, zero_mul]
  rw [eq]
  calc
    _ ≤ ∑ i ∈ active s c, |(b i-c i)*f i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ active s c, B := by
      refine sum_le_sum ?_
      intro i hi
      have hi' := (mem_filter.mp hi).1
      rw [abs_mul]
      have hbc : |b i-c i| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [(hb i).1,(hb i).2,(hc i).1,(hc i).2]
      exact (mul_le_of_le_one_left (abs_nonneg _) hbc).trans (h i hi')
    _ ≤ d*B := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc') hB

end PQSP
