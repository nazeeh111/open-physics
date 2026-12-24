import PQSP.Tree
import PQSP.Taylor

noncomputable section
namespace PQSP
open Finset

variable {ι : Type*} {d : ℕ} {φ : ι → Fin d → ℝ}

theorem Fits.sub {f g : ι → ℝ} (hf : Fits φ f) (hg : Fits φ g) :
    Fits φ (fun i => f i - g i) := by
  intro s a b h
  simp only [mul_sub, sum_sub_distrib, hf s a b h, hg s a b h]

theorem Fits.add {f g : ι → ℝ} (hf : Fits φ f) (hg : Fits φ g) :
    Fits φ (fun i => f i + g i) := by
  intro s a b h
  simp only [mul_add, sum_add_distrib, hf s a b h, hg s a b h]

theorem Fits.scale {f : ι → ℝ} (hf : Fits φ f) (r : ℝ) :
    Fits φ (fun i => f i * r) := by
  intro s a b h
  simp only [← mul_assoc, ← sum_mul, hf s a b h]

def features (w : ι → ℂ) (i : ι) (j : Fin 5) : ℝ :=
  if j = 0 then 1 else if j = 1 then (w i).re else if j = 2 then (w i).im
  else if j = 3 then ((w i)^2).re else ((w i)^2).im

theorem fits_feature (w : ι → ℂ) (j : Fin 5) :
    Fits (features w) (fun i => features w i j) := fun _ _ _ h => h j

theorem fits_one (w : ι → ℂ) : Fits (features w) (fun _ => 1) := by
  simpa [features] using fits_feature w 0

theorem fits_const (w : ι → ℂ) (r : ℝ) : Fits (features w) (fun _ => r) := by
  simpa using (fits_one w).scale r

theorem fits_approx (w : ι → ℂ) (s c : ℂ) (r : ℝ) :
    Fits (features w) (fun i => approxLog s c (w i) - r) := by
  have f1 : Fits (features w) (fun i => (w i).re) := by
    simpa [features] using fits_feature w 1
  have f2 : Fits (features w) (fun i => (w i).im) := by
    simpa [features] using fits_feature w 2
  have f3 : Fits (features w) (fun i => ((w i)^2).re) := by
    simpa [features] using fits_feature w 3
  have f4 : Fits (features w) (fun i => ((w i)^2).im) := by
    simpa [features] using fits_feature w 4
  let u := (s-c)⁻¹
  let A := c*u - c^2*u^2/2
  let B := -u + c*u^2
  let C := -(u^2)/2
  have eq (z : ℂ) : (c-z)/(s-c) - ((c-z)/(s-c))^2/2 = A+z*B+z^2*C := by
    unfold A B C u
    ring
  have line := (f1.scale B.re).sub (f2.scale B.im)
  have quad := (f3.scale C.re).sub (f4.scale C.im)
  simp only [approxLog, eq, Complex.add_re, Complex.mul_re]
  exact ((fits_const w _).add (((fits_const w _).add line).add quad)).sub (fits_const w _)

variable [Fintype ι] [DecidableEq ι] {κ : Type*} [DecidableEq κ]

def Balanced (w : ι → ℂ) (T : ℕ → ι → κ) (L : ℕ) (x : ι → ℝ) : Prop :=
  (∀ i, |x i| ≤ 1) ∧ (∑ i, x i = 0) ∧
    ∀ l ≤ L, ∀ t, ∀ f : ι → ℝ, Fits (features w) f →
      ∀ B : ℝ, 0 ≤ B → (∀ i ∈ cell (T l) t, |f i| ≤ B) →
      |Disc (cell (T l) t) x f| ≤ 5*B

theorem balanced_exists (w : ι → ℂ) (T : ℕ → ι → κ) (ht : Nested T) (L : ℕ)
    (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (m : ℕ) (hm : (Fintype.card ι : ℝ)*p = m) :
    ∃ s : Finset ι, s.card = m ∧ Balanced w T L (fun i => label s i - p) := by
  obtain ⟨b,hb,_,he,hd⟩ :=
    layer_round T ht (features w) L (fun _ => p) (fun _ => hp)
  have hs : ∑ i, b i = m := by
    simpa [hm] using (fits_one w univ _ _ he)
  obtain ⟨s,hc,hf⟩ := finalize b hb m hs
  refine ⟨s, hc, ?_, ?_, ?_⟩
  · intro i
    change |label s i - p| ≤ 1
    rw [abs_le]
    constructor <;> linarith [(label_box s i).1, (label_box s i).2, hp.1, hp.2]
  · simp [sum_sub_distrib, hc, hm]
  · intro l hl t f h B h0 h1
    obtain ⟨z, hz, hfix, heq, hc'⟩ := hd l hl t
    have hsn : Snap (cell (T l) t) (features w) (fun _ => p) (label s) :=
      ⟨z,hz,hfix.trans hf,heq,hc'⟩
    simpa using error_bound (label_box s) hsn h h0 h1

end PQSP
