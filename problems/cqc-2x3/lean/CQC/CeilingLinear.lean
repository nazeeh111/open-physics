import CQC.FifthControls

/-! The product of four linear forms, two of them equal.
One extra factor of (1-v)+v raises the homogeneous degree to five. -/
namespace CQC.Cover.Boxes.Recorded.Limit
open Fifth CQC.Cover.MomentBlock.Corner

def linear (f a b : Pair) : Fin 6 → ℤ :=
  let g := a.left*b.left
  let h := a.left*b.right+a.right*b.left
  let k := a.right*b.right
  let d := a.left+a.right
  let u := g*a.left
  let t := g*d+h*a.left
  let l := g*a.right+h*d+k*a.left
  let s := h*a.right+k*d
  let j := k*a.right
  ![f.left*u,f.left*t+f.right*u,f.left*l+f.right*t,f.left*s+f.right*l,
    f.left*j+f.right*s,f.right*j]

noncomputable section

theorem formula (i r a b c d v : ℝ) :
    let g := a*c
    let h := a*d+b*c
    let k := b*d
    let e := a+b
    let u := g*a
    let t := g*e+h*a
    let l := g*b+h*e+k*a
    let s := h*b+k*e
    let j := k*b
    (1-v)^5*(i*u)+(1-v)^4*v*(i*t+r*u)+(1-v)^3*v^2*(i*l+r*t)+
    (1-v)^2*v^3*(i*s+r*l)+(1-v)*v^4*(i*j+r*s)+v^5*(r*j) =
      join v i r*(join v a b)^2*join v c d := by
  dsimp only [join]
  ring

set_option maxHeartbeats 800000 in
theorem linear_value (v : ℝ) (f a b : Pair) :
    Fifth.eval v (linear f a b) = f.value v*(a.value v)^2*b.value v := by
  rw [Fifth.eval,sum_six]
  let g := a.left*b.left
  let h := a.left*b.right+a.right*b.left
  let k := a.right*b.right
  let d := a.left+a.right
  let u := g*a.left
  let t := g*d+h*a.left
  let l := g*a.right+h*d+k*a.left
  let s := h*a.right+k*d
  let j := k*a.right
  change (1-v)^5*((f.left*u:ℤ):ℝ)+(1-v)^4*v*((f.left*t+f.right*u:ℤ):ℝ)+
    (1-v)^3*v^2*((f.left*l+f.right*t:ℤ):ℝ)+(1-v)^2*v^3*((f.left*s+f.right*l:ℤ):ℝ)+
    (1-v)*v^4*((f.left*j+f.right*s:ℤ):ℝ)+v^5*((f.right*j:ℤ):ℝ) = _
  simp only [u,t,l,s,j,g,h,k,d,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  exact formula f.left f.right a.left a.right b.left b.right v

end
end CQC.Cover.Boxes.Recorded.Limit
