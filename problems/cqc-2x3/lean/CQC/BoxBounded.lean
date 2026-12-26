import CQC.BoxCertificate
import CQC.BoxReturn
import CQC.BoxRelease

/-! Section 5, bounded scores. The algebraic identifications are
stated separately for the ordinary trace and the Simpson price.
The reserve comparison is valid also for zero variance. -/
noncomputable section
namespace CQC.Cover.Boxes
open Matrix Finset CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Testing
open scoped Matrix ComplexOrder

theorem budget_bound {C : Mat B} (hc : C.PosSemidef) (D F : Readout)
    {x z : ℝ} (hd : x^2+z^2 < 1) :
    budget C D F x z ≤ square C D.op + square C F.op := by
  have hx : x^2 ≤ 1 := by linarith only [hd,sq_nonneg z]
  have hz : z^2 ≤ 1 := by linarith only [hd,sq_nonneg x]
  rw [budget,add_comm]
  exact add_le_add (mul_le_of_le_one_left (square_nonneg hc D.adjoint) hz)
    (mul_le_of_le_one_left (square_nonneg hc F.adjoint) hx)

def recovered (C : Mat B) (D F : Readout) (x z : ℝ) :=
  allowance x z*pricing C D.op + pricing C (x • mixed D F + symmProd D.op (mixed D F))

def spent (C : Mat B) (D F : Readout) (x z : ℝ) :=
  square C (mixed D F)+allowance x z*square C D.op

theorem release_identity (C : Mat B) (D F : Readout) (x z : ℝ) :
    release C D F x z = spent C D F x z - recovered C D F x z := by
  unfold release spent recovered
  ring

theorem zero_cost (C : Mat B) (Z : Fin 7 → Mat B) :
    square C (Price.linear Z 0) = 0 := by
  simp [Price.linear,square,Testing.expect]

theorem two_charges (C : Mat B) (b : Certificate 2) (Z : Fin 7 → Mat B) :
    Price.charges C Z b.m b.h =
      pricing C (Price.linear Z (b.m 0))/b.h 0 +
      pricing C (Price.linear Z (b.m 1))/b.h 1 := by
  rw [Price.charges,Fin.sum_univ_two]

theorem bounded {C : Mat B} {D F : Readout} {x z : ℝ} (h : Legal C D F x z)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (hd : x^2+z^2 < 1)
    (t u : Proposal) (ht : t.Valid x z) (hu : u.Valid z x) (hw : t.h+u.h = 2)
    (b : Certificate 2) (hb : b.Valid)
    (a f d e : ℝ) (ha : 0 ≤ a) (hf : 0 ≤ f) (hd' : 0 ≤ d) (he : 0 ≤ e)
    (hk : b.k = 0) (h0 : b.h 0 = t.h) (h1 : b.h 1 = u.h)
    (hm : Price.linear (features D.op F.op) (b.m 0) = t.trial D F x z)
    (hn : Price.linear (features D.op F.op) (b.m 1) = u.trial F D z x)
    (hr : Price.arithmetic C (features D.op F.op) b.E =
      t.initial C D F z + u.initial C F D x -
        (square C D.op + square C F.op)/100000000 -
        (a*localize C D.op x+f*localize C F.op z+d*spent C D F x z+e*spent C F D z x))
    (hp : Price.priced C (features D.op F.op) b.F =
      d*recovered C D F x z + e*recovered C F D z x)
    (hcert : b.test C (features D.op F.op) 0) :
    Both C D F x z := by
  have ha' := b.nonnegative hb h.state (features_star D.adjoint F.adjoint) hcert
  rw [Certificate.value,hk,zero_cost,two_charges,hm,hn,h0,h1,hr,hp,zero_div] at ha'
  have hf' := both_release h hx hz ha hf hd' he
  rw [release_identity,release_identity] at hf'
  refine ⟨t,u,ht,hu,?_⟩
  rw [hw,Proposal.net,Proposal.net]
  linarith only [ha',hf',budget_bound h.state D F hd]

end CQC.Cover.Boxes
