import CQC.RayFrame
import CQC.RayMeasure

/-! Application to classical measurement tables and von Neumann
entropy in bits. The qubit and joint spectra, measurement grids and
subnormalized binary blocks are supplied in spectral coordinates. -/

noncomputable section
namespace CQC.Ray
open CQC.Entropy CQC.Hidden CQC.Hidden.Spectral CQC.Hidden.Weights Finset

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {I A K : Type*} [Fintype I] [Fintype A] [Fintype K]
variable {z x y : ℝ} {U : OrthonormalBasis K ℂ E} {l : K → ℝ}
  {R : ClosedLaw I x z y}

theorem flatten (p : Fin 2 × A → ℝ) (e : Fin 2 → A → ℝ)
    (h : ∀ j i, p (j,i) = e j i) : entropy p = ∑ j, entropy (e j) := by
  simp only [entropy,Fintype.sum_prod_type,h,sum_neg_distrib]

/-- Spectrum identities linking Bob's two conditional blocks to
the pinching data and to the measured column probabilities. -/
structure BinaryData (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (D : Blocks U l R A) where
  Q : OrthonormalBasis I ℂ F
  V : OrthonormalBasis A ℂ F
  W : Fin 2 → OrthonormalBasis A ℂ F
  e : Fin 2 → A → ℝ
  pos : ∀ j i, 0 ≤ e j i
  marginal : firstMarg e = pair 1 z
  blocks : ∀ j i, born D.V U l (j,i) = e j i
  law : born Q V (avgDiag V (fun j => W j) e) =
    secondMarg (table Q (fun j => W j) e)

variable {D : Blocks U l R A}

def BinaryData.τ (b : BinaryData F D) := avgDiag b.V (fun j => b.W j) b.e

def BinaryData.measured (b : BinaryData F D) :=
  mutualBits (table b.Q (fun j => b.W j) b.e)

def BinaryData.forms (b : BinaryData F D) := localForm b.Q b.W b.e

def BinaryData.gapBits (b : BinaryData F D) :=
  quantumBits l b.τ x z y - mutualBits (binary R.p R.u) - b.measured

def crossedTerm (R : ClosedLaw I x z y) :=
  chi R - single R.p R.u x - single R.p R.v z

theorem gain_ineq (b : BinaryData F D) :
    b.measured * Real.log 2 + Recovery.gain * cost b.forms ≤ label D b.τ := by
  have hb := binary_gain b.Q b.V b.W b.pos b.law
  change b.measured + (Recovery.gain / Real.log 2) * cost b.forms ≤
    bits b.τ - conditionalBits b.e at hb
  rw [conditionalBits,b.marginal,bits,bits,div_mul_eq_mul_div,← sub_div,← sub_div] at hb
  rw [label,flatten _ _ b.blocks]
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hh := (le_div_iff₀ hp).mp hb
  rw [add_mul,div_mul_cancel₀ _ hp.ne'] at hh
  linarith only [hh]

theorem data_ineq (hl : ∀ i, 0 ≤ l i) (b : BinaryData F D) :
    (crossedTerm R + Recovery.gain * cost b.forms) / Real.log 2 ≤ b.gapBits := by
  have hi := pinch hl D b.τ
  have hg := gain_ineq b
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold BinaryData.gapBits
  rw [quantum_eq, mutualBits, table_information R.mass R.first, ← sub_div]
  apply (div_le_iff₀ hp).mpr
  rw [sub_mul,div_mul_cancel₀ _ hp.ne']
  unfold crossedTerm
  linarith only [hi,hg]

theorem crossed_only (hl : ∀ i, 0 ≤ l i) (b : BinaryData F D) :
    crossedTerm R / Real.log 2 ≤ b.gapBits := by
  have hc : 0 ≤ cost b.forms := sum_nonneg fun _ _ => columns_pos _ _
  refine le_trans ?_ (data_ineq hl b)
  exact div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg Recovery.gain_pos.le hc))
    (Real.log_nonneg (by norm_num))

variable {ι δ : Type*} [Fintype ι] [Fintype δ] {J : I ⊕ I → ι → ι → ℝ} {L β : ℝ}
  {M N : I → Form}

theorem corrected_bound (hl : ∀ i, 0 ≤ l i) (b : BinaryData F D)
    (C : Certificate δ J L) (T : Realization M N J β)
    (hL : 0 < L) (hβ : 0 ≤ β) (p q r s : ℝ)
    (h : b.forms = fun i => (M i).change p q r s) :
    (crossedTerm R + Recovery.gain * ((Form.idForm.change p q r s).low *
      max 0 (1+β-L-β*cost N))) / Real.log 2 ≤ b.gapBits := by
  have hc := data_ineq hl b
  rw [h] at hc
  refine le_trans ?_ hc
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (one_cost C T hL hβ p q r s)
    Recovery.gain_pos.le)

end CQC.Ray
