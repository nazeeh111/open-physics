import CQC.SmallForm
import CQC.SmallScoreSize

/-! The ten matrix comparisons of Appendix B. All parameters and
the exchange symmetry are explicit. The two vertex choices need
not coincide. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix CQC.Testing CQC.Cover.Boundary
open scoped Matrix ComplexOrder

def skewAt (C U : Mat B) := skew C (qroot C) U

def crossedPrice (C U V : Mat B) (x z : ℝ) := z^2*skewAt C U + x^2*skewAt C V

def tracePrice (C U V : Mat B) := normTrace V*skewAt C U + normTrace U*skewAt C V

def scorePrice (C U V : Mat B) (x z : ℝ) := z^2*square C U + x^2*square C V

def pairedPrice (C U V : Mat B) (x z l g m h : ℝ) :=
  (smallPhi C U V x z l g + smallPhi C V U z x m h)/2 +
    485/100*crossedPrice C U V x z + 99/1000*tracePrice C U V

def vertexL (i : Fin 4) : ℝ := if i.val%2 = 0 then 1 else 41/40
def vertexG (i : Fin 4) : ℝ := if i.val < 2 then 0 else 87/10000

/-- Explicit finite list of trace implications. Only the qutrit
appears and the two real scalars are unrestricted. -/
def SmallChecks : Prop :=
  ∀ i j : Fin 4, j ≤ i → ∀ {X Y : Frame B}, unbiased X Y →
    ∀ {C : Mat B}, C.PosSemidef → trace C = 1 →
    ∀ (a b : B → ℝ) (x z : ℝ),
    let U := likelihood X a
    let V := likelihood Y b
    expect C U = 0 → expect C V = 0 →
      scorePrice C U V x z/2000 ≤ pairedPrice C U V x z
        (vertexL i) (vertexG i) (vertexL j) (vertexG j)

theorem vertex {l g : ℝ} (h : MomentCost.corner l g) :
    ∃ i, vertexL i = l ∧ vertexG i = g := by
  rcases h with ⟨ha,hb⟩
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact ⟨0,by norm_num [vertexL,vertexG]⟩
  · exact ⟨2,by norm_num [vertexL,vertexG]⟩
  · exact ⟨1,by norm_num [vertexL,vertexG]⟩
  exact ⟨3,by norm_num [vertexL,vertexG,show (3 : Fin 4).val = 3 by rfl]⟩

theorem paired_swap (C U V : Mat B) (x z l g m h : ℝ) :
    pairedPrice C V U z x m h l g = pairedPrice C U V x z l g m h := by
  unfold pairedPrice crossedPrice tracePrice
  ring

theorem all_vertices (h : SmallChecks) {X Y : Frame B} (hp : unbiased X Y)
    {C : Mat B} (hc : C.PosSemidef) (ht : trace C = 1) (a b : B → ℝ) (x z : ℝ)
    (ha : expect C (likelihood X a) = 0) (hb : expect C (likelihood Y b) = 0)
    {l g l' g' : ℝ} (hs : MomentCost.corner l g) (hs' : MomentCost.corner l' g') :
    scorePrice C (likelihood X a) (likelihood Y b) x z / 2000 ≤
      pairedPrice C (likelihood X a) (likelihood Y b) x z l g l' g' := by
  obtain ⟨i,rfl,rfl⟩ := vertex hs
  obtain ⟨j,rfl,rfl⟩ := vertex hs'
  rcases le_total j i with he|he
  · exact h i j he hp hc ht a b x z ha hb
  have hv := h j i he (unbiased_reverse hp) hc ht b a z x hb ha
  rw [paired_swap,scorePrice,add_comm] at hv
  exact hv

theorem compare_box (h : SmallChecks) {Q R : Setting} (hp : paired Q R)
    {M : Mat AB} (hs : State M) (x z : ℝ) {l g m r : ℝ} (h1 : MomentCost.box l g)
    (h2 : MomentCost.box m r) :
    let C := redB M
    let U := centeredScore Q M
    let V := centeredScore R M
    scorePrice C U V x z / 2000 ≤ pairedPrice C U V x z l g m r := by
  let C := redB M
  let U := centeredScore Q M
  let V := centeredScore R M
  have hc := redB_psd hs.1
  have ht : trace C = 1 := (redB_trace M).trans hs.2
  have hu := centered_star Q M
  have hv := centered_star R M
  have ha := score_centered Q hs
  have hb := score_centered R hs
  rw [← mapped_id,mapped] at ha hb
  have hh := MomentCost.both (entries C U V x z hc hu) (entries C V U z x hc hv)
    (crossedPrice C U V x z) (tracePrice C U V) (scorePrice C U V x z) (by
      intro l g m r a b
      rw [MomentCost.paired,small_phi_eq,small_phi_eq]
      have hr := all_vertices h hp.2 hc ht _ _ x z ha hb a b
      change scorePrice C (mapped Q M id) (mapped R M id) x z / 2000 ≤
        pairedPrice C (mapped Q M id) (mapped R M id) x z l g m r at hr
      rw [mapped_id,mapped_id] at hr
      exact hr) h1 h2
  rw [MomentCost.paired,small_phi_eq,small_phi_eq] at hh
  exact hh

end CQC.Cover.Physical.Bloch
