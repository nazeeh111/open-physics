import CQC.LaneDigits
import CQC.SplitBlocks

/-!
The exponent positions 0,7,8,10 separate the three variables. All six
quadratic monomials occupy distinct positions from 14 through 20.
Higher products vanish modulo the twenty-first power of the base.
-/
noncomputable section
namespace CQC.Cover.Grid.Lanes
open CQC.Cover.Packed
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

noncomputable def digits (p : Quad) (i : Fin 21) : ℤ :=
  if i.val = 0 then p.a else
  if i.val = 7 then p.dx else
  if i.val = 8 then p.dy else
  if i.val = 10 then p.dz else
  if i.val = 14 then p.xx else
  if i.val = 15 then p.xy else
  if i.val = 16 then p.yy else
  if i.val = 17 then p.xz else
  if i.val = 18 then p.yz else
  if i.val = 20 then p.zz else 0

noncomputable def first (b : ℤ) (p : Quad) :=
  p.dx + b*p.dy + b^3*p.dz

noncomputable def second (b : ℤ) (p : Quad) :=
  p.xx + b*p.xy + b^2*p.yy + b^3*p.xz + b^4*p.yz + b^6*p.zz

private theorem zero_digits (b : ℤ) (f : Fin 0 → ℤ) : code b f = 0 := by
  simp only [code,Finset.univ_eq_empty,Finset.sum_empty]

theorem formula (b : ℤ) (p : Quad) :
    code b (digits p) = p.a + b^7*first b p + b^14*second b p := by
  simp only [code_succ,zero_digits]
  change p.a + b * (0 + b * (0 + b * (0 + b * (0 + b * (0 + b * (0 + b * (p.dx + b * (p.dy + b * (0 + b * (p.dz + b * (0 + b * (0 + b * (0 + b * (p.xx + b * (p.xy + b * (p.yy + b * (p.xz + b * (p.yz + b * (0 + b * (p.zz + b * (0))))))))))))))))))))) = _
  unfold first second
  ring

theorem raw_product (b : ℤ) (p q : Quad) :
    code b (digits p) * code b (digits q) ≡ code b (digits (p.raw q)) [ZMOD b^21] := by
  rw [formula,formula,formula]
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-(first b p * second b q + first b q * second b p +
      b^7 * second b p * second b q), ?_⟩
  simp only [first,second,Quad.raw]
  ring

theorem add_digits (p q : Quad) : digits (p+q) = (fun i => digits p i + digits q i) := by
  funext i
  fin_cases i <;> rfl

theorem sub_digits (p q : Quad) : digits (p + -q) = (fun i => digits p i - digits q i) := by
  funext i
  change digits (p.combine (q.map (· * (-1))) (· + ·)) i = _
  fin_cases i <;> simp [digits,Quad.combine,Quad.map,sub_eq_add_neg]

theorem round_digits (p : Quad) : digits (p.map nearest) = (fun i => nearest (digits p i)) := by
  funext i
  fin_cases i <;> rfl

theorem point_digits (v : ℤ) (b : ℤ) : code b (digits (Quad.point v)) = v := by
  rw [formula]
  simp [Quad.point,first,second]

def Small (p : Quad) : Prop := ∀ i, |digits p i| ≤ 2^92

theorem raw_bound {p q : Quad} (hp : Small p) (hq : Small q) (i : Fin 21) :
    |digits (p.raw q) i| ≤ 2^186 := by
  have prod (a b : Fin 21) : |digits p a*digits q b| ≤ 2^184 := by
    rw [abs_mul]
    exact (mul_le_mul (hp a) (hq b) (abs_nonneg _) (by decide : (0:ℤ) ≤ 2^92)).trans
      (by decide)
  have e {a b : ℤ} {u v : ℤ} (ha : |a| ≤ u) (hb : |b| ≤ v) : |a+b| ≤ u+v :=
    (abs_add_le _ _).trans (add_le_add ha hb)
  fin_cases i
  · exact (prod 0 0).trans (by decide)
  · exact (by decide : |(0:ℤ)| ≤ 2^186)
  · exact (by decide : |(0:ℤ)| ≤ 2^186)
  · exact (by decide : |(0:ℤ)| ≤ 2^186)
  · exact (by decide : |(0:ℤ)| ≤ 2^186)
  · exact (by decide : |(0:ℤ)| ≤ 2^186)
  · exact (by decide : |(0:ℤ)| ≤ 2^186)
  · exact (e (prod 0 7) (show |digits q 0 * digits p 7| ≤ 2^184 by rw [mul_comm]; exact prod 7 0)).trans (by decide)
  · exact (e (prod 0 8) (show |digits q 0 * digits p 8| ≤ 2^184 by rw [mul_comm]; exact prod 8 0)).trans (by decide)
  · exact (by decide : |(0:ℤ)| ≤ 2^186)
  · exact (e (prod 0 10) (show |digits q 0 * digits p 10| ≤ 2^184 by rw [mul_comm]; exact prod 10 0)).trans (by decide)
  · exact (by decide : |(0:ℤ)| ≤ 2^186)
  · exact (by decide : |(0:ℤ)| ≤ 2^186)
  · exact (by decide : |(0:ℤ)| ≤ 2^186)
  · exact (e (e (prod 0 14) (show |digits q 0 * digits p 14| ≤ 2^184 by rw [mul_comm]; exact prod 14 0)) (prod 7 7)).trans (by decide)
  · exact (e (e (e (prod 0 15) (show |digits q 0 * digits p 15| ≤ 2^184 by rw [mul_comm]; exact prod 15 0)) (prod 8 7)) (prod 7 8)).trans (by decide)
  · exact (e (e (prod 0 16) (show |digits q 0 * digits p 16| ≤ 2^184 by rw [mul_comm]; exact prod 16 0)) (prod 8 8)).trans (by decide)
  · exact (e (e (e (prod 0 17) (show |digits q 0 * digits p 17| ≤ 2^184 by rw [mul_comm]; exact prod 17 0)) (prod 10 7)) (prod 7 10)).trans (by decide)
  · exact (e (e (e (prod 0 18) (show |digits q 0 * digits p 18| ≤ 2^184 by rw [mul_comm]; exact prod 18 0)) (prod 10 8)) (prod 8 10)).trans (by decide)
  · exact (by decide : |(0:ℤ)| ≤ 2^186)
  · exact (e (e (prod 0 20) (show |digits q 0 * digits p 20| ≤ 2^184 by rw [mul_comm]; exact prod 20 0)) (prod 10 10)).trans (by decide)

end CQC.Cover.Grid.Lanes
#print axioms CQC.Cover.Grid.Lanes.formula
#print axioms CQC.Cover.Grid.Lanes.raw_product
#print axioms CQC.Cover.Grid.Lanes.add_digits
#print axioms CQC.Cover.Grid.Lanes.sub_digits
#print axioms CQC.Cover.Grid.Lanes.round_digits
#print axioms CQC.Cover.Grid.Lanes.point_digits
#print axioms CQC.Cover.Grid.Lanes.raw_bound
