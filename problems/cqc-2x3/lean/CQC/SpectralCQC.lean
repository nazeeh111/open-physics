import CQC.SpectralPinch

/-! Both bounds in bits. The two remaining information inequalities
are the weighted tradeoffs for the measurements of a common label. -/

noncomputable section
namespace CQC.Hidden.Spectral

open CQC.Entropy Weights

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {K J B : Type*} [Fintype K] [Fintype J] [Fintype B]
variable {z x y : ℝ} {U : OrthonormalBasis K ℂ E} {l : K → ℝ}

def pairedBits (Q : ClosedLaw J z x y) (R : ClosedLaw J x z y) :=
  mutualBits (binary R.p R.u) + mutualBits (binary Q.p Q.u)

def crossedBits (Q : ClosedLaw J z x y) (R : ClosedLaw J x z y) :=
  mutualBits (binary Q.p Q.v) + mutualBits (binary R.p R.v)

def thirdBits (Q : ClosedLaw J z x y) (R : ClosedLaw J x z y) :=
  mutualBits (binary Q.p Q.w) + mutualBits (binary R.p R.w)

def quantumBits (l : K → ℝ) (τ : B → ℝ) (z x y : ℝ) :=
  bits (marginalA z x y) + bits τ - bits l

theorem paired_eq (Q : ClosedLaw J z x y) (R : ClosedLaw J x z y) :
    pairedBits Q R = matched Q R / Real.log 2 := by
  simp only [pairedBits,mutualBits,table_information R.mass R.first,
    table_information Q.mass Q.first,matched,add_div]

theorem crossed_eq (Q : ClosedLaw J z x y) (R : ClosedLaw J x z y) :
    crossedBits Q R = Weights.crossed Q R / Real.log 2 := by
  simp only [crossedBits,mutualBits,table_information Q.mass Q.second,
    table_information R.mass R.second,Weights.crossed,add_div]

theorem third_eq (Q : ClosedLaw J z x y) (R : ClosedLaw J x z y) :
    thirdBits Q R = third Q R / Real.log 2 := by
  simp only [thirdBits,mutualBits,table_information Q.mass Q.third,
    table_information R.mass R.third,third,add_div]

theorem quantum_eq (l : K → ℝ) (τ : B → ℝ) (z x y : ℝ) :
    quantumBits l τ z x y = total l τ z x y / Real.log 2 := by
  simp only [quantumBits,total,bits,add_div,sub_div]

variable {Q : ClosedLaw J z x y} {R : ClosedLaw J x z y}

theorem bounds_bits (hl : ∀ i, 0 ≤ l i) (A : Blocks U l Q B)
    (D : Blocks U l R B) (τ : B → ℝ)
    (hx : Trade (single R.p R.u x) (single Q.p Q.v x) (label A τ))
    (hz : Trade (single Q.p Q.u z) (single R.p R.v z) (label D τ)) :
    10861/11242*pairedBits Q R + 23/54*thirdBits Q R ≤ quantumBits l τ z x y ∧
    452/525*pairedBits Q R + 4269/22258*crossedBits Q R + 323/718*thirdBits Q R ≤
      quantumBits l τ z x y := by
  have h := inputs hl A D τ hx hz
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [paired_eq,third_eq,crossed_eq,quantum_eq]
  constructor
  · simpa only [add_div,mul_div_assoc] using
      div_le_div_of_nonneg_right (relative_bound h) hp.le
  · simpa only [add_div,mul_div_assoc] using
      div_le_div_of_nonneg_right (crossed_bound h) hp.le

theorem sign_bits (hl : ∀ i, 0 ≤ l i) (A : Blocks U l Q B)
    (D : Blocks U l R B) (τ : B → ℝ)
    (hx : Trade (single R.p R.u x) (single Q.p Q.v x) (label A τ))
    (hz : Trade (single Q.p Q.u z) (single R.p R.v z) (label D τ))
    (h : 2*pairedBits Q R ≤ 25*thirdBits Q R ∨ 29*pairedBits Q R ≤ 40*crossedBits Q R) :
    pairedBits Q R + 433/93483600*pairedBits Q R ≤ quantumBits l τ z x y := by
  obtain ⟨ha,hb⟩ := bounds_bits hl A D τ hx hz
  have hy : 0 ≤ thirdBits Q R := by
    rw [third_eq]
    exact div_nonneg (add_nonneg (last_nonneg Q) (last_nonneg R))
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  rcases h with h|h
  · have hm := single_nonneg R.pos R.mass R.first (fun i => by
      linarith only [R.ball i,sq_nonneg (R.v i),sq_nonneg (R.w i)])
    have hn := single_nonneg Q.pos Q.mass Q.first (fun i => by
      linarith only [Q.ball i,sq_nonneg (Q.v i),sq_nonneg (Q.w i)])
    have hs : 0 ≤ pairedBits Q R := by
      rw [paired_eq]
      exact div_nonneg (add_nonneg hm hn) (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    linarith only [ha,hs,h]
  · linarith only [hb,hy,h]

end CQC.Hidden.Spectral
