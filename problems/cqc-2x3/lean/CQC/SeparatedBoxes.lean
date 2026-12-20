import CQC.SeparatedPacking

/-! Cleared homogeneous expressions for the support estimate.
The parameters choose the endpoints of one of the fourteen boxes. -/

namespace CQC.Separated
open CQC.Packing
abbrev F := Formula
structure Row where
  m : F
  p : F
  q : F
  s : F

def row (D T₀ T U W H e E₀ f F₀ : F) : Row :=
  let m := 204959*U-250000*e*F₀-53500*f*E₀
  let A := 205000*E₀-418100*e
  let B := 205000*F₀-418100*f
  let c := 500*(m*D+205000*U*W*W*H)
  let L := c-500*A*D*F₀
  let K := c-107*B*D*E₀
  let M := 500*K*A*F₀-107*L*B*E₀
  let S := 500*K*A*F₀+107*L*B*E₀
  let J := 53500*D*A*B*U
  ⟨M, S*T₀+2*J*T, S*T₀-2*J*T, m*(L*K*T₀*T₀-J*D*T*T)⟩

def form (w₀ w₁ t₀ t₁ z i u : ℕ) : F :=
  let wl := Formula.atom ⟨1,0,0,0⟩ zero
  let wh := Formula.atom zero ⟨1,0,0,0⟩
  let el := Formula.atom ⟨0,1,0,0⟩ zero
  let eh := Formula.atom zero ⟨0,1,0,0⟩
  let fl := Formula.atom ⟨0,0,1,0⟩ zero
  let fh := Formula.atom zero ⟨0,0,1,0⟩
  let tl := Formula.atom ⟨0,0,0,1⟩ zero
  let th := Formula.atom zero ⟨0,0,0,1⟩
  let W₀ := 50*(wl+wh)
  let W := Formula.const w₀*wl+Formula.const w₁*wh
  let E₀ := 500*(el+eh)
  let E := 93*eh
  let F₀ := 500*(fl+fh)
  let G := 93*fh
  let T₀ := 80*(tl+th)
  let T := Formula.const t₀*tl+Formula.const t₁*th
  let U := E₀*F₀
  let H := 4999*(35*W₀*W₀*W₀*W₀+21*W₀*W₀*W*W+15*W*W*W*W)
  let D := 525000*W₀*W₀*W₀*W₀*W₀*W₀
  let r := row D T₀ T U W H E E₀ G F₀
  let s := row D T₀ T U W H G F₀ E E₀
  let C := 2*(Formula.const (8-z)*r.s*s.m+Formula.const (8+z)*s.s*r.m)
  let P := Formula.const (8-z)*r.p*s.m+Formula.const (8+z)*s.p*r.m-
      Formula.const (2*z*i)*r.m*s.m*T₀
  let J := Formula.const (8-z)*r.q*s.m+Formula.const (8+z)*s.q*r.m-
      Formula.const (2*z*(2-i))*r.m*s.m*T₀
  let N := Formula.const (1-u)*(407*(T₀-3*T)*(W₀*W₀-W*W)*U+
      1000*(W₀+W)*W₀*(E*F₀+E₀*G)*T₀+814*(T₀-T)*W*W*U)
  let R := 407*W*W*(3*T₀-T)*U-N
  407*C*(3*T₀-T)-205000*H*(P*(T₀+T)*N+J*(T₀-T)*R)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem box1 : (form 20 21 0 20 1 0 0).pass = true := by decide +kernel

theorem box2 : (form 20 21 20 25 1 0 0).pass = true := by decide +kernel

theorem box3 : (form 20 21 25 30 1 0 0).pass = true := by decide +kernel

theorem box4 : (form 20 21 30 40 1 0 0).pass = true := by decide +kernel

theorem box5 : (form 20 21 40 80 1 0 0).pass = true := by decide +kernel

theorem box6 : (form 20 21 0 20 1 2 0).pass = true := by decide +kernel

theorem box7 : (form 20 21 20 30 1 2 0).pass = true := by decide +kernel

theorem box8 : (form 20 21 30 40 1 2 0).pass = true := by decide +kernel

theorem box9 : (form 20 21 40 80 1 2 0).pass = true := by decide +kernel

theorem box10 : (form 20 21 0 16 1 2 1).pass = true := by decide +kernel

theorem box11 : (form 21 50 0 20 0 0 0).pass = true := by decide +kernel

theorem box12 : (form 21 50 20 30 0 0 0).pass = true := by decide +kernel

theorem box13 : (form 21 50 30 40 0 0 0).pass = true := by decide +kernel

theorem box14 : (form 21 50 40 80 0 0 0).pass = true := by decide +kernel

end CQC.Separated
