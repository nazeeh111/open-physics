import CQC.VerticalSlope
import CQC.VerticalRemainder
import CQC.VerticalEnclosures

/-! Error control for a first divided difference in either
variable. The bounds are stated after multiplication by the
nonnegative displacement and permit coincident endpoints. -/
noncomputable section
namespace CQC.Cover.Vertical
open Finset MeasureTheory CQC.MomentLift

theorem integrated_gap {f g : UnitParam → ℝ} {d : ℝ}
    (hf : Integrable f law) (hg : Integrable g law)
    (h : ∀ p, 0 ≤ g p-f p ∧ g p-f p ≤ d) :
    0 ≤ (∫ p, g p ∂law)-(∫ p, f p ∂law) ∧ (∫ p, g p ∂law)-(∫ p, f p ∂law) ≤ d := by
  rw [← integral_sub hg hf]
  have hi : Integrable (fun p => g p-f p) law := hg.sub hf
  refine ⟨integral_nonneg (fun i => (h i).1),?_⟩
  have he : (∫ _ : UnitParam, d ∂law) = d := by simp
  exact (integral_mono hi (integrable_const d) (fun p => (h p).2)).trans_eq he

variable {a b s t r : ℝ}

theorem outer_step (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a ≤ s) (ht : b ≤ t) (n : ℕ) :
    (0 ≤ kTerm s t n-kTerm a b n ∧ kTerm s t n-kTerm a b n ≤ (s+t)^n-(a+b)^n) ∧
    (0 ≤ wTerm s t n-wTerm a b n ∧ wTerm s t n-wTerm a b n ≤ (s+t)^n-(a+b)^n) := by
  have e (p : UnitParam) :
      (p.val*s+t)^n-(p.val*a+b)^n ≤ (s+t)^n-(a+b)^n := by
    have he := mul_le_of_le_one_left ha p.property.2
    have hu := mul_le_of_le_one_left (sub_nonneg.mpr hs) p.property.2
    exact power_step (add_nonneg (mul_nonneg p.property.1 ha) hb)
      (add_le_add (mul_le_mul_of_nonneg_left hs p.property.1) ht)
      (add_le_add he le_rfl) (by linarith only [hu]) n
  have h (p : UnitParam) := term_step (mul_nonneg p.property.1 ha) hb
    (mul_le_mul_of_nonneg_left hs p.property.1) ht n
  obtain ⟨h₀,h₁⟩ := integrable_inner a b n
  obtain ⟨h₂,h₃⟩ := integrable_inner s t n
  exact ⟨integrated_gap h₀ h₂ fun p => ⟨(h p).1.1,(h p).1.2.trans (e p)⟩,
    integrated_gap h₁ h₃ fun p => ⟨(h p).2.1,(h p).2.2.trans (e p)⟩⟩

def Encloses (d ε Q A : ℝ) := Q ≤ A ∧ A ≤ Q+d*ε

theorem increments {f g : ℕ → ℝ} {A B x y : ℝ} (hf : HasSum f A) (hg : HasSum g B)
    (hx : 0 ≤ x) (hy : x ≤ y) (hr : y ≤ r) (hd : r < 1)
    (h : ∀ n, 0 ≤ g n-f n ∧ g n-f n ≤ y^n-x^n) (n : ℕ) :
    Encloses (y-x) (tailRate n r) (partialSum g n-partialSum f n) (B-A) := by
  obtain ⟨h₁,h₂⟩ := tail_increment hf hg hx hy (hr.trans_lt hd) (fun i => (h i).1)
    (fun i => (h i).2) n
  constructor
  · linarith only [h₁]
  linarith only [h₂.trans (tail_gap hx hy hr hd n)]

theorem first_differences (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a ≤ s) (ht : b ≤ t)
    (hr : s+t ≤ r) (hd : r < 1) (n : ℕ) :
    let d := s+t-(a+b)
    let ε := tailRate n r
    Encloses d ε (partialSum (kPolynomial s t) n-partialSum (kPolynomial a b) n)
      (K s t-K a b) ∧
    Encloses d ε (partialSum (wPolynomial s t) n-partialSum (wPolynomial a b) n)
      (W s t-W a b) ∧
    Encloses d ε (partialSum (termD s t) n-partialSum (termD a b) n)
      (D s t-D a b) := by
  have hx := add_nonneg ha hb
  have hy := add_le_add hs ht
  have p := ha.trans hs
  have q := hb.trans ht
  have ht' := hr.trans_lt hd
  have hb' := hy.trans_lt ht'
  obtain ⟨hf,hg⟩ := outer_series ha hb hb'
  obtain ⟨hi,hj⟩ := outer_series p q ht'
  dsimp only
  rw [← poly_k,← poly_k,← poly_w,← poly_w]
  exact ⟨increments hf hi hx hy hr hd (fun i => (outer_step ha hb hs ht i).1) n,
    increments hg hj hx hy hr hd (fun i => (outer_step ha hb hs ht i).2) n,
    increments (series_D ha hb hb') (series_D p q ht') hx hy hr hd
      (fun i => (term_step ha hb hs ht i).1) n⟩

end CQC.Cover.Vertical
