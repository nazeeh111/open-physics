import CQC.CoverReadout

/-! Holevo's bound with its two-sided equality condition for arbitrary
subnormalized matrix blocks, including empty rows of the measured table. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix CQC.Entropy Finset
open scoped Matrix ComplexOrder Kronecker InnerProductSpace ComplexConjugate

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]

omit [DecidableEq ι] in
theorem information_swap (p : J → ι → ℝ) : mutualBits (Function.swap p) = mutualBits p := by
  unfold mutualBits information
  have ha : firstMarg (Function.swap p) = secondMarg p := rfl
  have hb : secondMarg (Function.swap p) = firstMarg p := rfl
  rw [ha,hb,add_comm]
  simp only [entropy,Function.swap,sum_neg_distrib]
  rw [sum_comm (s := (univ : Finset ι)) (t := (univ : Finset J))]

omit [Fintype J] in
theorem table_observed {U : J → Frame ι} {d : J → ι → ℝ} {L : J → Mat ι}
    [Nonempty ι] (h : ∀ j, Resolves (L j) (U j) (d j)) (Q : Frame ι) :
    table (frameONB Q) (fun j => frameONB (U j)) d = fun j => observed Q (L j) := by
  funext j
  exact born_observed (h j) Q

theorem marginal_table {L : J → Mat ι} {N : Mat ι} (hs : ∑ j, L j = N) (Q : Frame ι) :
    secondMarg (fun j => observed Q (L j)) = observed Q N := by
  rw [← hs, observed_sum]
  funext i
  rw [Finset.sum_apply]
  rfl

variable [Nonempty ι]

theorem ensemble_information {L : J → Mat ι} {N : Mat ι}
    (hl : ∀ j, (L j).PosSemidef) (hn : N.PosSemidef) (hs : ∑ j, L j = N)
    (Q : Frame ι) (p : J → ι → ℝ) (hp : ∀ j, observed Q (L j) = p j) :
    mutualBits p ≤ vonNeumann N + bits (firstMarg p) - ∑ j, vonNeumann (L j) ∧
    (vonNeumann N + bits (firstMarg p) - ∑ j, vonNeumann (L j) ≤ mutualBits p →
      ∀ (j : J) (w : ι → ℝ), (∀ i, p j i = w i * observed Q N i) →
        L j = likelihood Q w * N ∧ L j = N * likelihood Q w) := by
  choose U d hU hd using fun j => state_spectrum (hl j)
  obtain ⟨V,e,hV,he⟩ := state_spectrum hn
  let F := fun j => frameONB (U j)
  have tab : table (frameONB Q) (fun j => F j) d = p :=
    (table_observed hU Q).trans (funext hp)
  have col : secondMarg p = observed Q N := by
    rw [← tab, table_observed hU]
    exact marginal_table hs Q
  have avg : avgDiag (frameONB V) (fun j => F j) d = e := by
    change secondMarg (table (frameONB V) (fun j => F j) d) = e
    rw [table_observed hU, marginal_table hs, observed_spectrum hV]
  have row : firstMarg p = firstMarg d := by
    rw [← tab]
    exact table_first _ (fun j => (F j).orthonormal) d
  have val : bits e - conditionalBits d =
      vonNeumann N + bits (firstMarg p) - ∑ j, vonNeumann (L j) := by
    rw [entropy_eq hn.isHermitian hV,row]
    simp_rw [fun j => entropy_eq (hl j).isHermitian (hU j)]
    rw [conditionalBits, Finset.sum_div]
    simp only [bits]
    ring
  rw [← val]
  constructor
  · have b := holevo (frameONB Q) (frameONB V) (u := fun j => F j)
      (fun j => (F j).orthonormal) hd
    rw [tab,avg] at b
    exact b
  intro hz j w hw
  have eq : born (frameONB Q) (frameONB V) (avgDiag (frameONB V) (fun j => F j) d) =
      secondMarg (table (frameONB Q) (fun j => F j) d) := by
    rw [avg,tab,born_observed hV,col]
  have b := Recovery.holevo_equality (frameONB Q) (frameONB V) F hd eq
    (by rw [avg,tab]; exact hz)
  apply extend_ratio hn (w := w)
  · intro i
    rw [hp j, hw]
  intro i k
  have hb := b j i k
  rw [avg,tab,col] at hb
  rw [hp, ← spectral_entry (hU j), ← spectral_entry hV]
  exact hb

end CQC.Cover.Physical
