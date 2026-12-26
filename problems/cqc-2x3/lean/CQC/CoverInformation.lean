import CQC.CoverConditional

/-! The two classical-quantum informations for a pair of measurements and
their joint entropy bound. These statements do not require unbiasedness. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix CQC.Entropy Finset
open scoped Matrix ComplexOrder Kronecker InnerProductSpace ComplexConjugate

open CQC.Cover.Gibbs

def qubitLabel (U : Frame A) (M : Mat AB) :=
  vonNeumann (redB M) + bits (observed U (redA M)) - ∑ i, vonNeumann (condB U M i)

def tritLabel (V : Frame B) (M : Mat AB) :=
  vonNeumann (redA M) + bits (observed V (redB M)) - ∑ j, vonNeumann (condA V M j)

theorem row_law (Q : Setting) (M : Mat AB) :
    firstMarg (bornTable Q M) = observed Q.first (redA M) :=
  funext (first_table Q M)

theorem col_law (Q : Setting) (M : Mat AB) :
    secondMarg (bornTable Q M) = observed Q.second (redB M) :=
  funext (second_table Q M)

theorem bits_grid (Q : Setting) (M : Mat AB) :
    bits (observed (basisPair Q) M) = ∑ i, bits (bornTable Q M i) := by
  change bits (Function.uncurry (bornTable Q M)) = _
  simp only [bits,entropy,Fintype.sum_prod_type,Function.uncurry_apply_pair,
    ← Finset.sum_div,sum_neg_distrib]

theorem mutual_split {I J : Type*} [Fintype I] [Fintype J] (p : I → J → ℝ) :
    mutualBits p = bits (firstMarg p) + bits (secondMarg p) - ∑ i, bits (p i) := by
  rw [mutualBits,information,sub_div,add_div,Finset.sum_div]
  rfl

theorem labels_gap (Q : Setting) {M : Mat AB} (hm : M.PosSemidef) :
    qubitLabel Q.first M + tritLabel Q.second M - mutualBits (bornTable Q M) ≤
      quantum M := by
  have h := entropy_grid Q hm
  rw [bits_grid] at h
  rw [qubitLabel,tritLabel,quantum,mutual_split,row_law,col_law]
  linarith only [h]

theorem qubit_measurement (Q : Setting) {M : Mat AB} (hm : M.PosSemidef) :
    mutualBits (bornTable Q M) ≤ qubitLabel Q.first M ∧
    (qubitLabel Q.first M ≤ mutualBits (bornTable Q M) →
    ∀ (i : A) (w : B → ℝ),
      (∀ j, bornTable Q M i j = w j * observed Q.second (redB M) j) →
        condB Q.first M i = likelihood Q.second w * redB M ∧
        condB Q.first M i = redB M * likelihood Q.second w) := by
  have h := ensemble_information (condB_psd Q.first hm) (redB_psd hm)
    (condB_total Q.first M) Q.second _ (condB_table Q M)
  rw [row_law] at h
  exact h

theorem trit_measurement (Q : Setting) {M : Mat AB} (hm : M.PosSemidef) :
    mutualBits (bornTable Q M) ≤ tritLabel Q.second M := by
  have h := (ensemble_information (condA_psd Q.second hm) (redA_psd hm)
    (condA_total Q.second M) Q.first _ (condA_table Q M)).1
  rw [information_swap, show firstMarg (Function.swap (bornTable Q M)) =
    observed Q.second (redB M) from col_law Q M] at h
  exact h

theorem quantum_domination (Q : Setting) {M : Mat AB} (hm : M.PosSemidef) :
    mutualBits (bornTable Q M) ≤ tritLabel Q.second M ∧
      tritLabel Q.second M ≤ quantum M := by
  refine ⟨trit_measurement Q hm,?_⟩
  linarith only [labels_gap Q hm,(qubit_measurement Q hm).1]

theorem table_law {M : Mat AB} (hs : State M) (Q : Setting) :
    0 ≤ mutualBits (bornTable Q M) ∧
      (mutualBits (bornTable Q M) = 0 ↔ ∀ i j, bornTable Q M i j =
        observed Q.first (redA M) i * observed Q.second (redB M) j) := by
  have h := independent_table (born_nonnegative Q hs.1)
    (by rw [born_total,hs.2,Complex.one_re])
  rw [row_law,col_law] at h
  exact h

/-- For a nontrivial binary readout to preserve all Holevo information,
the average must already be diagonal in that basis. -/
theorem qubit_rigidity {Q : Setting} {M : Mat AB} (hs : State M)
    {L : B → Mat A} (hl : ∀ j, (L j).PosSemidef) (ht : ∑ j, L j = redA M)
    (hp : ∀ j, observed Q.first (L j) = Function.swap (bornTable Q M) j)
    (hi : vonNeumann (redA M) + bits (observed Q.second (redB M)) -
      ∑ j, vonNeumann (L j) ≤ mutualBits (bornTable Q M)) :
    Resolves (redA M) Q.first (observed Q.first (redA M)) ∨
      mutualBits (bornTable Q M) = 0 := by
  have e := (ensemble_information hl (redA_psd hs.1) ht Q.first _ hp).2
  rw [information_swap, show firstMarg (Function.swap (bornTable Q M)) =
    observed Q.second (redB M) from col_law Q M] at e
  let T := coordinates Q.first (redA M)
  by_cases ht' : ∀ i k, i ≠ k → T i k = 0
  · left
    change T = _
    ext i k : 1
    by_cases h : i = k
    · subst k
      rw [diagR,diagonal_apply_eq,observed_real Q.first (redA_psd hs.1)]
    rw [diagR,diagonal_apply_ne _ h,ht' i k h]
  right
  push_neg at ht'
  obtain ⟨i,k,hik,hne⟩ := ht'
  apply (table_law hs Q).2.mpr
  intro a j
  let w : A → ℝ := fun b => bornTable Q M b j / observed Q.first (redA M) b
  have hw (b : A) : bornTable Q M b j = w b * observed Q.first (redA M) b := by
    by_cases h : observed Q.first (redA M) b = 0
    · have hle : bornTable Q M b j ≤ observed Q.first (redA M) b := by
        rw [← row_law]
        exact single_le_sum (s := univ) (fun l _ => born_nonnegative Q hs.1 b l) (mem_univ j)
      rw [h,mul_zero]
      exact (hle.trans h.le).antisymm (born_nonnegative Q hs.1 b j)
    exact (div_mul_cancel₀ _ h).symm
  have eq := e hi j w hw
  have hc := congrArg (coordinates Q.first) (eq.1.symm.trans eq.2)
  rw [coordinates_mul,coordinates_mul,show coordinates Q.first (likelihood Q.first w) =
    diagR w from likelihood_resolves _ _] at hc
  have hij := congrArg (fun S : Mat A => S i k) hc
  simp only [diagR,diagonal_mul,mul_diagonal] at hij
  rw [mul_comm _ (w k : ℂ)] at hij
  have he : w i = w k := Complex.ofReal_injective (mul_right_cancel₀ hne hij)
  have hconst (b : A) : w b = w i := by
    rcases ((by decide : ∀ x y z : Fin 2, y ≠ z → x = y ∨ x = z) b i k hik) with h|h
    · rw [h]
    · rw [h,he]
  have ht' : observed Q.second (redB M) j = w i := by
    rw [← col_law,secondMarg]
    simp_rw [fun b => (hw b).trans (congrArg (· * observed Q.first (redA M) b) (hconst b))]
    rw [← Finset.mul_sum, observed_total,redA_trace,hs.2,Complex.one_re,mul_one]
  rw [hw, hconst, ht', mul_comm]

end CQC.Cover.Physical
