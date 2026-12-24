import PQSP.Tree
import Mathlib.Analysis.Complex.Basic

/-! Plane dyadic grids. Their origin is fixed independently of the observation. -/
noncomputable section
open Finset
namespace PQSP
abbrev Key := ℤ × ℤ
def ix (l : ℕ) (x : ℝ) : ℤ := ⌊x * 2^l⌋
def key (l : ℕ) (z : ℂ) : Key := (ix l z.re, ix l z.im)
def rad (l : ℕ) : ℝ := 2 / 2^l
def block (u : ℤ) (n : ℕ) : Finset ℤ := (range n).image (fun i : ℕ => u+(i:ℤ))

lemma rad_pos (l : ℕ) : 0 < rad l := by unfold rad; positivity
lemma rad_next (l : ℕ) : rad (l+1) = rad l/2 := by unfold rad; rw [pow_succ]; ring

lemma ix_lo (l : ℕ) (x : ℝ) : (ix l x : ℝ) ≤ x * 2^l := Int.floor_le _
lemma ix_hi (l : ℕ) (x : ℝ) : x * 2^l < (ix l x : ℝ)+1 := Int.lt_floor_add_one _

lemma ix_step (l : ℕ) (x : ℝ) :
    2 * ix l x ≤ ix (l+1) x ∧ ix (l+1) x < 2 * ix l x+2 := by
  have hu := ix_hi (l+1) x
  have hl := ix_lo (l+1) x
  rw [pow_succ] at hu hl
  have a : (2 : ℝ) * (ix l x : ℝ) < (ix (l+1) x : ℝ)+1 := by linarith [ix_lo l x]
  have b : (ix (l+1) x : ℝ) < 2 * (ix l x : ℝ)+2 := by linarith [ix_hi l x]
  have ha : 2 * ix l x < ix (l+1) x+1 := by exact_mod_cast a
  have hb : ix (l+1) x < 2 * ix l x+2 := by exact_mod_cast b
  omega

lemma block_mem {x u : ℤ} {n : ℕ} (a : u ≤ x) (b : x < u+n) : x ∈ block u n := by
  refine mem_image.mpr ⟨(x-u).toNat,mem_range.mpr ?_,?_⟩ <;> omega

lemma block_card (u : ℤ) (n : ℕ) : (block u n).card ≤ n :=
  card_image_le.trans (by rw [card_range])

lemma ix_parent {l : ℕ} {x y : ℝ} (h : ix (l+1) x = ix (l+1) y) :
    ix l x = ix l y := by
  have hx := ix_step l x
  have hy := ix_step l y
  omega

lemma ix_close {l : ℕ} {x y : ℝ} (h : ix l x = ix l y) : |x-y| ≤ 1/2^l := by
  have p : 0 < (2:ℝ)^l := by positivity
  rw [le_div_iff₀ p, ← abs_of_pos p, ← abs_mul, abs_le]
  have hx := ix_hi l x
  have hx' := ix_lo l x
  rw [h] at hx hx'
  constructor <;> linarith [ix_hi l y, ix_lo l y]

lemma ix_near {l : ℕ} {x y : ℝ} (h : |x-y| ≤ 2*rad l) :
    ix l y ∈ block (ix l x-4) 9 := by
  have p : 0 < (2:ℝ)^l := by positivity
  have b : |x-y| * 2^l ≤ 4 := by
    rw [← le_div_iff₀ p]
    apply h.trans
    unfold rad; apply le_of_eq; ring
  rw [← abs_of_pos p, ← abs_mul, abs_le] at b
  have a1 : (ix l x : ℝ)-4 < (ix l y : ℝ)+1 := by linarith [ix_lo l x, ix_hi l y]
  have a2 : (ix l y : ℝ) < (ix l x : ℝ)+5 := by linarith [ix_hi l x, ix_lo l y]
  have a : ix l x - 4 < ix l y+1 := by exact_mod_cast a1
  have c : ix l y < ix l x+5 := by exact_mod_cast a2
  apply block_mem <;> omega

def children (u : Key) := block (2*u.1) 2 ×ˢ block (2*u.2) 2
def neighbors (u : Key) := block (u.1-4) 9 ×ˢ block (u.2-4) 9

lemma child_count (u : Key) : (children u).card ≤ 4 := by
  rw [children, card_product]
  exact Nat.mul_le_mul (block_card _ _) (block_card _ _)

lemma neighbor_count (u : Key) : (neighbors u).card ≤ 81 := by
  rw [neighbors, card_product]
  exact Nat.mul_le_mul (block_card _ _) (block_card _ _)

lemma key_child (l : ℕ) (z : ℂ) : key (l+1) z ∈ children (key l z) := by
  apply mem_product.mpr
  constructor
  · have h := ix_step l z.re
    exact block_mem h.1 (by simpa using h.2)
  · have h := ix_step l z.im
    exact block_mem h.1 (by simpa using h.2)

lemma key_near {l : ℕ} {s z : ℂ} (h : ‖s-z‖ ≤ 2*rad l) :
    key l z ∈ neighbors (key l s) := by
  have h₁ : |s.re-z.re| ≤ 2*rad l := (Complex.abs_re_le_norm (s-z)).trans h
  have h₂ : |s.im-z.im| ≤ 2*rad l := (Complex.abs_im_le_norm (s-z)).trans h
  rw [neighbors, mem_product]
  exact ⟨ix_near h₁,ix_near h₂⟩

lemma key_close {l : ℕ} {s z : ℂ} (h : key l s = key l z) :
    ‖s-z‖ ≤ rad l := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im]
  have h1 : ix l s.re = ix l z.re := congrArg Prod.fst h
  have h2 : ix l s.im = ix l z.im := congrArg Prod.snd h
  exact (add_le_add (ix_close h1) (ix_close h2)).trans (by unfold rad; apply le_of_eq; ring)

variable {ι : Type*}
def grid (w : ι → ℂ) (l : ℕ) (i : ι) := key l (w i)
theorem grid_nested (w : ι → ℂ) : Nested (grid w) := by
  intro l m h
  induction h with
  | refl => exact fun {_ _} e => e
  | @step n _ ih =>
    intro i j e
    apply ih
    have h1 : ix (n+1) (w i).re = ix (n+1) (w j).re := congrArg Prod.fst e
    have h2 : ix (n+1) (w i).im = ix (n+1) (w j).im := congrArg Prod.snd e
    exact Prod.ext (ix_parent h1) (ix_parent h2)

variable [Fintype ι]
def kids (w : ι → ℂ) (l : ℕ) (u : Key) :=
  (cell (grid w l) u).image (grid w (l+1))

lemma kids_count (w : ι → ℂ) (l : ℕ) (u : Key) : (kids w l u).card ≤ 4 := by
  apply le_trans _ (child_count u)
  apply card_le_card
  intro v hv
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
  rw [← mem_cell.mp hi]
  exact key_child l (w i)

lemma child_subset {w : ι → ℂ} {l : ℕ} {u v : Key} (hv : v ∈ kids w l u) :
    cell (grid w (l+1)) v ⊆ cell (grid w l) u := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
  intro j hj
  exact mem_cell.mpr ((grid_nested w (Nat.le_succ l) (mem_cell.mp hj)).trans (mem_cell.mp hi))

lemma child_sum (w : ι → ℂ) (l : ℕ) (u : Key) (f : ι → ℝ) :
    ∑ i ∈ cell (grid w l) u, f i =
      ∑ v ∈ kids w l u, ∑ i ∈ cell (grid w (l+1)) v, f i := by
  have ht : ∀ i ∈ cell (grid w l) u, grid w (l+1) i ∈ kids w l u :=
    fun i h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to ht f]
  refine sum_congr rfl ?_
  intro v hv
  have eq : (cell (grid w l) u).filter (fun i => grid w (l+1) i = v) =
      cell (grid w (l+1)) v := by
    ext i; rw [mem_filter]
    exact ⟨fun h => mem_cell.mpr h.2, fun h => ⟨child_subset hv h, mem_cell.mp h⟩⟩
  rw [eq]

end PQSP
