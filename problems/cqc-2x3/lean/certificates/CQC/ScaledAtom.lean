import CQC.SparseWeight

/-! Constant multiplication on the dyadic jet, and the seven fixed
degrees used in rescaling. The rounded error is exactly the original
one, even in the zero and unit cases. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Fragments.Sparse
open CQC.Cover.Grid Scaling
set_option maxHeartbeats 2100000
set_option maxRecDepth 65536

theorem times_one (a : J) : a.times (J.integer 1) = a := by
  have ne : J.integer 1 ≠ (0:J) := by decide +kernel
  by_cases h : a = 0
  · subst a; simp [J.times]
  by_cases e : a = J.integer 1
  · subst a; simp [J.times,ne]
  simp [J.times,h,e,ne]

theorem one_times (a : J) : (J.integer 1).times a = a := by
  have ne : J.integer 1 ≠ (0:J) := by decide +kernel
  by_cases h : a = 0
  · subst a; simp [J.times]
  simp [J.times,h,ne]

noncomputable def powers (a b : J) : Fin 7 → J :=
  ![a,b,a*a,b*b,a.times b,(a*a).times b,a.times (b*b)]

theorem powers_eq (a b : J) (i : Fin 7) : powers a b i = scaleAtJ a b i := by
  fin_cases i
  · exact (times_one a).symm
  · exact (one_times b).symm
  · exact (times_one (a*a)).symm
  · exact (one_times (b*b)).symm
  · rfl
  · rfl
  · rfl

noncomputable def plain (n : ℤ) (e : I) (q : J) : J :=
  ⟨q.poly.map (fun a => nearest (n*a)),
    I.sym (up (|n| * q.rem.mag + (q.poly.size + q.rem.mag)*e.mag + 5*unit))⟩

theorem plain_eq (n : ℤ) (e : I) (q : J) :
    plain n e q = (⟨Quad.point n,e⟩ : J) * q := by
  change _ = J.mk (((Quad.point n).raw q.poly).map nearest)
    (I.sym (up (J.error ⟨Quad.point n,e⟩ q)))
  unfold plain
  simp only [Quad.point,Quad.map,Quad.raw,J.error,J.loss,Quad.size,Quad.linearSize,
    Quad.squareSize,abs_zero,zero_mul,mul_zero,add_zero,zero_add]

noncomputable def constant (n : ℤ) (e : I) (q : J) : J :=
  if n = 0 ∧ e = I.point 0 then 0
  else if q = 0 then 0
  else if n = unit ∧ e = I.point 0 then q
  else if q = J.integer 1 then ⟨Quad.point n,e⟩
  else plain n e q

theorem point_eq (n k : ℤ) (e : I) :
    (⟨Quad.point n,e⟩ : J) = J.point k ↔ n = k ∧ e = I.point 0 := by
  simp only [J.point,J.mk.injEq,Quad.point,Quad.mk.injEq,and_true]

theorem constant_eq (n : ℤ) (e : I) (q : J) :
    constant n e q = (⟨Quad.point n,e⟩ : J).times q := by
  have a : (⟨Quad.point n,e⟩ : J) = 0 ↔ n = 0 ∧ e = I.point 0 := point_eq n 0 e
  have b : (⟨Quad.point n,e⟩ : J) = J.integer 1 ↔ n = unit ∧ e = I.point 0 := by
    rw [J.integer,one_mul,point_eq]
  simp only [constant,J.times,plain_eq,a,b,ite_or]

noncomputable def coefficient (m : ℤ) (q : J) : J :=
  let r := I.rat m 10000000000000
  constant r.mid (r-I.point r.mid) q

theorem coefficient_eq (m : ℤ) (q : J) :
    coefficient m q = (J.fraction m 10000000000000).times q :=
  constant_eq _ _ _

end CQC.Cover.Boxes.Recorded.Concrete.Fragments.Sparse
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Sparse.powers_eq
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Sparse.plain_eq
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Sparse.constant_eq
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Sparse.coefficient_eq
