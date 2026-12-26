import CQC.AxisZero
import CQC.CoverEnsemble

/-! An entropy bound with its rigidity statement for actual qubit matrices.
The block sum is the reference, with all spectral choices internal. -/
noncomputable section
namespace CQC.Cover.Physical
open Matrix CQC.Entropy Finset
open scoped Matrix ComplexOrder InnerProductSpace

theorem centered_ensemble {J : Type*} [Fintype J] {L : J → Mat A} {N : Mat A}
    (hl : ∀ j, (L j).PosSemidef) (hn : N.PosSemidef) (hs : ∑ j, L j = N)
    {X Z : Frame A} (hm : unbiased X Z) (hf : ∀ i, observed X N i = 1/2)
    {p q : J → A → ℝ} (hp : ∀ j, observed X (L j) = p j) (hq : ∀ j, observed Z (L j) = q j) :
    mutualBits p + mutualBits q ≤ vonNeumann N + bits (firstMarg p) - ∑ j, vonNeumann (L j) ∧
    (vonNeumann N + bits (firstMarg p) - ∑ j, vonNeumann (L j) ≤ mutualBits p + mutualBits q →
      coordinates Z N 0 1 = 0 ∨ (mutualBits p = 0 ∧ mutualBits q = 0)) := by
  choose U d hU hd using fun j => state_spectrum (hl j)
  obtain ⟨V,e,hV,_⟩ := state_spectrum hn
  let u := fun j => frameONB (U j)
  have px : table (frameONB X) (fun j => u j) d = p := (table_observed hU X).trans (funext hp)
  have pz : table (frameONB Z) (fun j => u j) d = q := (table_observed hU Z).trans (funext hq)
  have avg (W : Frame A) :
      avgDiag (frameONB W) (fun j => u j) d = observed W N := by
    change secondMarg (table (frameONB W) (fun j => frameONB (U j)) d) = _
    rw [table_observed hU, marginal_table hs]
  have av : avgDiag (frameONB V) (fun j => u j) d = e := (avg V).trans (observed_spectrum hV)
  have aX (i : A) : avgDiag (frameONB X) (fun j => u j) d i = 1/2 := by
    rw [avg,hf]
  have mub (i k : A) : ‖⟪frameONB X i,frameONB Z k⟫_ℂ‖^2 = 1/2 := by
    rw [frameONB_inner, ← Complex.normSq_eq_norm_sq]
    simpa [A] using hm i k
  have row : firstMarg p = firstMarg d := by
    rw [← px]
    exact table_first _ (fun j => (u j).orthonormal) d
  have val : vonNeumann N + bits (firstMarg p) - ∑ j, vonNeumann (L j) =
      bits e - conditionalBits d := by
    rw [entropy_eq hn.isHermitian hV, row]
    simp_rw [fun j => entropy_eq (hl j).isHermitian (hU j)]
    rw [conditionalBits, Finset.sum_div]
    simp only [bits]
    ring
  rw [val]
  constructor
  · have b := fair_ensemble (frameONB X) (frameONB Z) (frameONB V)
      (w := fun j => u j) (fun j => (u j).orthonormal) hd mub aX
    rwa [px,pz,av] at b
  intro he
  have fit : born (frameONB Z) (frameONB V) (avgDiag (frameONB V) (fun j => u j) d) =
      secondMarg (table (frameONB Z) (fun j => u j) d) := by
    rw [av,born_observed hV]
    exact (avg Z).symm
  have r := FairEquality.fair_rigidity (frameONB X) (frameONB Z) (frameONB V) u hd mub aX fit
    (by rw [av,px,pz]; exact he)
  rw [px,pz,av] at r
  rcases r with r|r
  · left
    rw [← spectral_entry hV]
    exact r
  exact .inr r

end CQC.Cover.Physical
