import CQC.CornerConvex

/-! Homogeneous polynomials in two nonnegative coordinates.
The binomial coefficients are included in the data. Two squared
linear factors clear the two possible spectral rescalings. -/
namespace CQC.Cover.Boxes.Recorded.Fifth
open CQC.Cover.MomentBlock CQC.Cover.MomentBlock.Corner Finset

structure Pair where
  left : ℤ
  right : ℤ

def unitPair : Pair := ⟨1,1⟩

def product (f a b : Pair) : Fin 6 → ℤ :=
  let g := a.left*b.left
  let h := a.left*b.right+a.right*b.left
  let k := a.right*b.right
  let u := g*g
  let v := 2*g*h
  let w := h*h+2*g*k
  let s := 2*h*k
  let t := k*k
  ![f.left*u,f.left*v+f.right*u,f.left*w+f.right*v,f.left*s+f.right*w,
    f.left*t+f.right*s,f.right*t]

noncomputable section

def Pair.value (a : Pair) (v : ℝ) := join v a.left a.right

def weight (v : ℝ) : Fin 6 → ℝ :=
  ![(1-v)^5,(1-v)^4*v,(1-v)^3*v^2,(1-v)^2*v^3,(1-v)*v^4,v^5]

def eval (v : ℝ) (p : Fin 6 → ℤ) := ∑ i, weight v i*(p i:ℝ)

theorem unit_value (v : ℝ) : unitPair.value v = 1 := by
  simp [unitPair,Pair.value,join]

theorem weight_nonneg {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) (i : Fin 6) :
    0 ≤ weight v i := by
  have h := sub_nonneg.mpr hv.2
  have hv' := hv.1
  fin_cases i <;> simp [weight] <;> positivity

theorem one_pos {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) :
    ∃ i, 0 < weight v i := by
  rcases hv.2.eq_or_lt with e | e
  · refine ⟨5,?_⟩; simp [e,weight]
  exact ⟨0,pow_pos (sub_pos.mpr e) 5⟩

theorem sum_six (f : Fin 6 → ℝ) :
    ∑ i, f i = f 0+f 1+f 2+f 3+f 4+f 5 := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_five]
  change f 0+(f 1+f 2+f 3+f 4+f 5) = _
  ring

theorem product_identity (l r a b c d t : ℝ) :
    let g := a*c
    let h := a*d+b*c
    let k := b*d
    let u := g*g
    let v := 2*g*h
    let w := h*h+2*g*k
    let s := 2*h*k
    let j := k*k
    (1-t)^5*(l*u)+(1-t)^4*t*(l*v+r*u)+(1-t)^3*t^2*(l*w+r*v)+
    (1-t)^2*t^3*(l*s+r*w)+(1-t)*t^4*(l*j+r*s)+t^5*(r*j) =
      join t l r*(join t a b)^2*(join t c d)^2 := by
  dsimp only [join]
  ring

set_option maxHeartbeats 800000 in
theorem product_eval (v : ℝ) (f a b : Pair) :
    eval v (product f a b) = f.value v*(a.value v)^2*(b.value v)^2 := by
  rw [eval,sum_six]
  let g := a.left*b.left
  let h := a.left*b.right+a.right*b.left
  let k := a.right*b.right
  let u := g*g
  let t := 2*g*h
  let l := h*h+2*g*k
  let s := 2*h*k
  let j := k*k
  change (1-v)^5*((f.left*u:ℤ):ℝ)+(1-v)^4*v*((f.left*t+f.right*u:ℤ):ℝ)+
    (1-v)^3*v^2*((f.left*l+f.right*t:ℤ):ℝ)+(1-v)^2*v^3*((f.left*s+f.right*l:ℤ):ℝ)+
    (1-v)*v^4*((f.left*j+f.right*s:ℤ):ℝ)+v^5*((f.right*j:ℤ):ℝ) = _
  simp only [u,t,l,s,j,g,h,k,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  exact product_identity f.left f.right a.left a.right b.left b.right v

theorem eval_add (v : ℝ) (f g : Fin 6 → ℤ) :
    eval v (fun i => f i+g i) = eval v f+eval v g := by
  simp only [eval,Int.cast_add,mul_add,sum_add_distrib]

theorem eval_sub (v : ℝ) (f g : Fin 6 → ℤ) :
    eval v (fun i => f i-g i) = eval v f-eval v g := by
  simp only [eval,Int.cast_sub,mul_sub,sum_sub_distrib]

theorem eval_scale (v : ℝ) (k : ℤ) (f : Fin 6 → ℤ) :
    eval v (fun i => k*f i) = k*eval v f := by
  rw [eval,eval,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Int.cast_mul,mul_left_comm]

end
end CQC.Cover.Boxes.Recorded.Fifth
