import CQC.FifthControls

/-! Homogenization in the two directions separately. The mean
x enters quadratically, while z enters with degree at most six. -/
namespace CQC.Cover.Boxes.Recorded.Limit
open Fifth CQC.Cover.MomentBlock.Corner Finset

abbrev Node := Fin 3 × Fin 7
abbrev Row := Fin 7 → ℤ

def extend (c : Pair) (f : Fin 6 → ℤ) : Row :=
  let l := c.left
  let r := c.right
  ![l*f 0,l*f 1+r*f 0,l*f 2+r*f 1,l*f 3+r*f 2,l*f 4+r*f 3,l*f 5+r*f 4,r*f 5]

def grid (c : Pair) (p : ℕ → Row) (i : Node) :=
  let l := c.left
  let r := c.right
  let a := p 0 i.2
  let b := p 2 i.2
  ![l*a,l*b+r*a,r*b] i.1

noncomputable section

def seven (v : ℝ) : Fin 7 → ℝ :=
  ![(1-v)^6,(1-v)^5*v,(1-v)^4*v^2,(1-v)^3*v^3,(1-v)^2*v^4,(1-v)*v^5,v^6]

def three (u : ℝ) : Fin 3 → ℝ := ![(1-u)^2,(1-u)*u,u^2]

def weight (u v : ℝ) (i : Node) := three u i.1 * seven v i.2

def rowValue (v : ℝ) (p : Row) := ∑ i, seven v i * (p i:ℝ)

theorem weight_nonnegative {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hv : v ∈ Set.Icc (0:ℝ) 1) (i : Node) : 0 ≤ weight u v i := by
  have a := hu.1
  have b := sub_nonneg.mpr hu.2
  have c := hv.1
  have d := sub_nonneg.mpr hv.2
  have hx (k : Fin 3) : 0 ≤ three u k := by fin_cases k <;> simp [three] <;> positivity
  have hy (k : Fin 7) : 0 ≤ seven v k := by fin_cases k <;> simp [seven] <;> positivity
  exact mul_nonneg (hx _) (hy _)

theorem weight_positive {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hv : v ∈ Set.Icc (0:ℝ) 1) : ∃ i, 0 < weight u v i := by
  have hx : ∃ k, 0 < three u k := by
    rcases hu.2.eq_or_lt with h | h
    · exact ⟨2,by simp [h,three]⟩
    exact ⟨0,pow_pos (sub_pos.mpr h) 2⟩
  have hy : ∃ k, 0 < seven v k := by
    rcases hv.2.eq_or_lt with h | h
    · exact ⟨6,by simp [h,seven]⟩
    exact ⟨0,pow_pos (sub_pos.mpr h) 6⟩
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  exact ⟨(i,j),mul_pos hi hj⟩

theorem sum_seven (f : Fin 7 → ℝ) :
    ∑ i, f i = f 0+f 1+f 2+f 3+f 4+f 5+f 6 := by
  rw [Fin.sum_univ_succ,sum_six]
  change f 0+(f 1+f 2+f 3+f 4+f 5+f 6) = _
  ring

theorem row_add (v : ℝ) (p q : Row) :
    rowValue v (fun i => p i + q i) = rowValue v p + rowValue v q := by
  simp only [rowValue,Int.cast_add,mul_add,sum_add_distrib]

theorem row_sub (v : ℝ) (p q : Row) :
    rowValue v (fun i => p i - q i) = rowValue v p - rowValue v q := by
  simp only [rowValue,Int.cast_sub,mul_sub,sum_sub_distrib]

theorem row_scale (v : ℝ) (k : ℤ) (p : Row) :
    rowValue v (fun i => k*p i) = (k:ℝ)*rowValue v p := by
  rw [rowValue,rowValue,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Int.cast_mul,mul_left_comm]

set_option maxHeartbeats 600000 in
theorem extend_value (v : ℝ) (c : Pair) (f : Fin 6 → ℤ) :
    rowValue v (extend c f) = c.value v * Fifth.eval v f := by
  rw [rowValue,sum_seven,Fifth.eval,sum_six]
  let l := c.left
  let r := c.right
  change (1-v)^6*((l*f 0:ℤ):ℝ)+(1-v)^5*v*((l*f 1+r*f 0:ℤ):ℝ)+
    (1-v)^4*v^2*((l*f 2+r*f 1:ℤ):ℝ)+(1-v)^3*v^3*((l*f 3+r*f 2:ℤ):ℝ)+
    (1-v)^2*v^4*((l*f 4+r*f 3:ℤ):ℝ)+(1-v)*v^5*((l*f 5+r*f 4:ℤ):ℝ)+
    v^6*((r*f 5:ℤ):ℝ) = join v l r *
    ((1-v)^5*(f 0:ℝ)+(1-v)^4*v*(f 1:ℝ)+(1-v)^3*v^2*(f 2:ℝ)+
      (1-v)^2*v^3*(f 3:ℝ)+(1-v)*v^4*(f 4:ℝ)+v^5*(f 5:ℝ))
  simp only [Int.cast_add,Int.cast_mul,join]
  ring

theorem grid_value (u v : ℝ) (c : Pair) (p : ℕ → Row) :
    (∑ i : Node, weight u v i * (grid c p i:ℝ)) =
      c.value u * join u (rowValue v (p 0)) (rowValue v (p 2)) := by
  rw [Fintype.sum_prod_type,Fin.sum_univ_three]
  have hx (k : Fin 3) :
      (∑ j : Fin 7, weight u v (k,j) * (grid c p (k,j):ℝ)) =
      three u k * rowValue v (fun j => grid c p (k,j)) := by
    simp only [weight,rowValue,mul_sum,mul_assoc]
  rw [hx,hx,hx]
  let l := c.left
  let r := c.right
  change (1-u)^2*rowValue v (fun i => l*p 0 i) +
    (1-u)*u*rowValue v (fun i => l*p 2 i+r*p 0 i)+
    u^2*rowValue v (fun i => r*p 2 i) =
    join u l r*join u (rowValue v (p 0)) (rowValue v (p 2))
  rw [row_add,row_scale,row_scale,row_scale,row_scale]
  unfold join
  ring

end
end CQC.Cover.Boxes.Recorded.Limit
