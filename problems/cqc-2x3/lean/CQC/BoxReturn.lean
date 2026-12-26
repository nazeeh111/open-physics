import CQC.BoxTrial

/-! Two trial orders, or one reverse trial and the inexpensive
skew bound. All weights are explicit. The qutrit comparison uses the
normalization for twice the natural-log information deficit. -/
noncomputable section
namespace CQC.Cover.Boxes
open Matrix CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Cover.Boundary CQC.Testing
open scoped Matrix ComplexOrder

def credit (C : Mat B) (D F : Readout) :=
  2/3*skew C (qroot C) F.op - 107/500*square C D.op

def Both (C : Mat B) (D F : Readout) (x z : ℝ) : Prop :=
  ∃ t u : Proposal, t.Valid x z ∧ u.Valid z x ∧
    (t.h+u.h)*(budget C D F x z/200000000) ≤ t.net C D F x z + u.net C F D z x

def One (C : Mat B) (D F : Readout) (x z : ℝ) : Prop :=
  ∃ (u : Proposal) (h : ℝ), u.Valid z x ∧ 0 ≤ h ∧
    (h+u.h)*(budget C D F x z/200000000) ≤ h*credit C D F + u.net C F D z x

/-- A condition on a single qutrit and two centered score vectors.
There is no qubit, entropy or joint-state hypothesis in this test. -/
def At (x z : ℝ) : Prop :=
  ∀ (C : Mat B) (D F : Readout), Legal C D F x z → Both C D F x z ∨ One C D F x z

theorem credit_bound {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hi : Interior M) :
    credit (redB M) (Readout.ofSetting Q M) (Readout.ofSetting R M) ≤
      2*Real.log 2 * defect Q R M := by
  rw [credit,Readout.measured_square Q ⟨hi.1.posSemidef,hi.2.1⟩,Readout.original]
  exact cheap hp hi

theorem reverse_bound (u : Proposal) {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hi : Interior M)
    (hu : u.Valid (mean (bornTable R M)) (mean (bornTable Q M))) :
    u.net (redB M) (Readout.ofSetting R M) (Readout.ofSetting Q M)
      (mean (bornTable R M)) (mean (bornTable Q M)) ≤ u.h*(2*Real.log 2 * defect Q R M) := by
  have a := u.physical (unbiased_reverse hp) hi hu
  rwa [show defect R Q M = defect Q R M by rw [defect,defect,
    add_comm (Entropy.mutualBits (bornTable R M))]] at a

theorem collect {a b r t u g : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hc : (a+b)*(r/200000000) ≤ t+u) (ht : t ≤ a*(2*g)) (hu : u ≤ b*(2*g)) :
    1/400000000*r ≤ g := by
  have h := hc.trans (add_le_add ht hu)
  rw [← add_mul] at h
  linarith only [le_of_mul_le_mul_left h (add_pos_of_nonneg_of_pos ha hb)]

theorem actual {Q R : Setting} (hp : paired Q R) {M : Mat AB} (hi : Interior M)
    (h : At (mean (bornTable Q M)) (mean (bornTable R M))) :
    1/400000000*reserve Q R M ≤ Real.log 2 * defect Q R M := by
  have hs : State M := ⟨hi.1.posSemidef,hi.2.1⟩
  rcases h _ _ _ (measured_legal hp hs) with ⟨t,u,ht,hu,he⟩|⟨u,w,hu,hw,he⟩
  · have a := t.physical hp.1 hi ht
    have b := reverse_bound u hp.1 hi hu
    rw [measured_budget Q R hs] at he
    rw [mul_assoc 2 (Real.log 2)] at a b
    exact collect ht.positive.le hu.positive he a b
  have a := mul_le_mul_of_nonneg_left (credit_bound hp.1 hi) hw
  have b := reverse_bound u hp.1 hi hu
  rw [measured_budget Q R hs] at he
  rw [mul_assoc 2 (Real.log 2)] at a b
  exact collect hw hu.positive he a b

end CQC.Cover.Boxes
