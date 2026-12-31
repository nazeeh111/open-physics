import CQC.SignalTags

/-! Every point of the closed parameter rectangle gives a genuine
positive semidefinite matrix of trace one. The two projectors on the
qutrit are fixed. The parametrization is affine in the two heights. -/
noncomputable section
namespace CQC.TwoSignals
open Matrix Finset CQC.Cover.Physical CQC.Signals CQC.Lift
open scoped Matrix ComplexOrder Kronecker
set_option maxHeartbeats 5200000

theorem tagged_hermitian {L : Mat B} (hL : L.IsHermitian) (a b y : ℝ) :
    (spin a b y ⊗ₖ L).IsHermitian := by
  have h := spin_hermitian a b y
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp only [conjTranspose_apply,kronecker_apply,StarMul.star_mul,
    h.apply,hL.apply,mul_comm]

theorem tagged_affine (a b y z t s : ℝ) (L : Mat B) (h : t+s = 1) :
    spin a b (t*y+s*z) ⊗ₖ L =
    t • (spin a b y ⊗ₖ L) + s • (spin a b z ⊗ₖ L) := by
  rw [spin_affine _ _ _ _ _ _ h]
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp only [Matrix.add_apply,Matrix.smul_apply,kronecker_apply,Complex.real_smul]
  ring

theorem tagged_state {a b y u : ℝ} (h : a^2+b^2+u^2 = 1) (hy : |y| ≤ u)
    {L : Mat B} (hl : L.IsHermitian) (hs : L*L = L) (ht : trace L = 1) :
    State (spin a b y ⊗ₖ L) := by
  have pure (z : ℝ) (hz : a^2+b^2+z^2 = 1) : State (spin a b z ⊗ₖ L) := by
    constructor
    · have k := posSemidef_conjTranspose_mul_self (spin a b z ⊗ₖ L)
      rwa [(tagged_hermitian hl _ _ _).eq,← mul_kronecker_mul,spin_square hz,hs] at k
    rw [trace_kronecker,spin_trace,ht,mul_one]
  obtain ⟨t,ht',e⟩ := interpolate hy
  rw [← e,tagged_affine _ _ _ _ _ _ _ (sub_add_cancel 1 t)]
  exact line_state (pure (-u) (by rwa [neg_sq])) (pure u h) ht'

theorem prepare_state {a b c d p u v : ℝ} {w : ℝ × ℝ}
    (hu : a^2+b^2+u^2 = 1) (hv : c^2+d^2+v^2 = 1)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ rectangle u v) :
    State (prepare a b c d p w) := by
  have l := tagged_state hu hw.1 labels.herm_left labels.project_left labels.trace_left
  have r := tagged_state hv hw.2 labels.herm_right labels.project_right labels.trace_right
  rw [prepare,mixture,add_comm]
  exact line_state r l hp

theorem prepare_affine (a b c d p : ℝ) (w r : ℝ × ℝ) {t s : ℝ} (h : t+s = 1) :
    prepare a b c d p (t • w + s • r) =
      t • prepare a b c d p w + s • prepare a b c d p r := by
  simp only [prepare,mixture,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,tagged_affine _ _ _ _ _ _ _ h,smul_add,smul_smul]
  rw [mul_comm p t,mul_comm p s,mul_comm (1-p) t,mul_comm (1-p) s]
  abel

theorem prepare_hermitian (a b c d p : ℝ) (w : ℝ × ℝ) :
    (prepare a b c d p w).IsHermitian := by
  rw [prepare,mixture,add_comm]
  exact line_hermitian (tagged_hermitian labels.herm_right _ _ _)
    (tagged_hermitian labels.herm_left _ _ _) p

theorem prepare_transpose (a b c d p : ℝ) (w : ℝ × ℝ) :
    (prepare a b c d p w)ᵀ = prepare a b c d p (-w) := by
  have trans (x z y : ℝ) (L : Mat B) (h : Lᵀ = L) :
      (spin x z y ⊗ₖ L)ᵀ = spin x z (-y) ⊗ₖ L := by
    rw [← spin_transpose]
    ext ⟨i,j⟩ ⟨k,l⟩ : 1
    have hk : L l j = L j l := congrArg (fun M : Mat B => M j l) h
    simp only [transpose_apply,kronecker_apply,hk]
  have base : basisLabelᵀ = basisLabel := by simp [basisLabel,selector]
  have flat : flatLabelᵀ = flatLabel := rfl
  unfold prepare mixture
  rw [transpose_add,transpose_smul,transpose_smul,trans _ _ _ _ base,trans _ _ _ _ flat]
  rfl

end CQC.TwoSignals
#print axioms CQC.TwoSignals.tagged_hermitian
#print axioms CQC.TwoSignals.tagged_affine
#print axioms CQC.TwoSignals.tagged_state
#print axioms CQC.TwoSignals.prepare_state
#print axioms CQC.TwoSignals.prepare_affine
#print axioms CQC.TwoSignals.prepare_hermitian
#print axioms CQC.TwoSignals.prepare_transpose
