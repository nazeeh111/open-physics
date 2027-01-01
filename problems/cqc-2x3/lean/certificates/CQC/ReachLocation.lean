import CQC.ReachGeometry

/-! Three bias tests with rational endpoints, assembled from six closed
bands. Only the ordered sector 0 ≤ x ≤ z is used. The lower right corner
of the bottom band can be omitted since x ≤ z. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Reach
set_option maxHeartbeats 4000000

def domain (x z : ℝ) : Prop :=
  (x ≤ 22641509/100000000 ∧ z ≤ 2/5) ∨ (x ≤ 39/200 ∧ z ≤ 3/5) ∨
  (x ≤ 4/25 ∧ z ≤ 31/50)

theorem locate {x z : ℝ} (hx : 0 ≤ x) (ho : x ≤ z) (hz : 1/5 ≤ z)
    (hd : domain x z) : located x z := by
  have xlim : x ≤ 22641509/100000000 := by
    rcases hd with a|a|a <;> linarith only [a.1]
  have zlim : z ≤ 31/50 := by
    rcases hd with a|a|a <;> linarith only [a.2]
  rcases le_total z (1/4) with h|h
  · rcases le_total x (43/200) with u|u
    · apply base x z <;> norm_num [Geometry.coord, Set.mem_Icc] <;>
        constructor <;> linarith only [hx,hz,u,h]
    apply tip x z <;> norm_num [Geometry.coord, Set.mem_Icc] <;>
      constructor <;> linarith only [u,xlim,ho,h]
  rcases le_or_gt x (4/25) with u|u
  · rcases le_total z (1/2) with w|w
    · apply center x z <;> norm_num [Geometry.coord, Set.mem_Icc] <;>
        constructor <;> linarith only [hx,u,h,w]
    apply top x z <;> norm_num [Geometry.coord, Set.mem_Icc] <;>
      constructor <;> linarith only [hx,u,w,zlim]
  rcases le_or_gt z (2/5) with w|w
  · apply right x z <;> norm_num [Geometry.coord, Set.mem_Icc] <;>
      constructor <;> linarith only [u,xlim,h,w]
  have last : x ≤ 39/200 ∧ z ≤ 3/5 := by
    rcases hd with a|a|a
    · exact False.elim ((not_le.mpr w) a.2)
    · exact a
    exact False.elim ((not_le.mpr u) a.1)
  apply upper x z <;> norm_num [Geometry.coord, Set.mem_Icc] <;>
    constructor <;> linarith only [u,w,last.1,last.2]

end CQC.Cover.Boxes.Recorded.Concrete.Reach
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Reach.locate
