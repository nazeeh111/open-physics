import CQC.BoundFront
import CQC.BoundPivot
import CQC.UnitStrip

/-! Assemble both unrestricted matrices. The credit numerator
appears separately, so the input table needs no reciprocal of x. -/
noncomputable section
namespace CQC.Cover.Boxes.Enclose
open CQC.Cover.Grid Recorded CQC.Testing.Trial
variable {V : Zone}

def prepareU (p : ArrayAt V) (x z dx ex dz ez W R θ : Bound V) (N D : Block V) :
    Pivoted V :=
  let L := standard V
  let H := sRead p
  let A := frontForm p D x z +
    backForm H x (p 42) (half (c*p 38)) (p 44) (p 45) (p 46)
  let G := frontRow p D z dz ez W
  let S := backRow H x z (p 43) (p 42) (half (c*p 38)) dx ex R
  let K := (Bound.fraction 9 4*p 4) • square (L 0)
  let E := A + expense L z (p 6) 0 (p 7) - K -
    (Bound.fraction 1 100000000 : Bound V) • reserve V - N
  let F := refund L z (p 6) 0 - (two : Bound V) • cross (L 1) G + K
  let a := D 1 2
  let g := D 1 5
  { A := E
    B := E+F+D
    m := ![x • (G-shifted a (p 2) g), S]
    h := ![p 0-p 3,two-p 0]
    k := upper a (p 2) g
    p := p 3
    numerator := budget x z (p 0) θ (p 6) }

variable {p : Params} {x : ℝ}

theorem g_row (hx : 0 < x) (hp : 0 < p 0) (z : ℝ) (m : Atom) :
    (freeCase p x z m).G = Raw.frontRow p m x z := by
  dsimp only [FreePlan.G,freeCase]
  rw [add_sub_cancel,Raw.u_first hx hp]

theorem l_row (hx : 0 < x) (hp : 0 < p 0) (z : ℝ) (m : Atom) :
    (freeCase p x z m).L = Raw.frontRow p m x z - upperRow (m.D 1 2) (p 2) (m.D 1 5) := by
  dsimp only [freeCase]
  rw [Raw.u_first hx hp]

theorem h_row (hx : 0 < x) (hk : 0 < 2-p 0) (z : ℝ) (m : Atom) :
    (freeCase p x z m).H =
    Raw.backRow (secondMoment p) x z (p 43) (p 42) (Vertical.c*p 38/2) :=
  Raw.u_second hx hk z

theorem prepareU_at (t : V.Domain) (p : ArrayAt V) (x z dx ex dz ez W R θ : Bound V)
    (N D : Block V) (m : Atom) (hx : 0 < x.real t) (hb : UBase (vec t p))
    (hn : mat t N = m.N) (hd : mat t D = m.D) (hθ : θ.real t = m.θ)
    (hdx : dx.real t = d (x.real t)) (hex : ex.real t = e (x.real t))
    (hdz : dz.real t = d (z.real t)) (hez : ez.real t = e (z.real t))
    (hw : W.real t = Vertical.W (x.real t^2) (z.real t^2))
    (hr : R.real t = Vertical.W (z.real t^2) (x.real t^2)) :
    let q := freeCase (vec t p) (x.real t) (z.real t) m
    (prepareU p x z dx ex dz ez W R θ N D).Agrees x t
      (q.system (x.real t) (z.real t)) q.ξ := by
  intro q
  have hp := hb.weight
  have hk : 0 < 2-vec t p 0 := hb.reverse.1
  have e1 := frontForm_at t p D x z m hd
  have e2 := frontRow_at t p D x z dz ez W m hd hdz hez hw
  have e3 := backRow_at t (sRead p) x z (p 43) (p 42) (half (c*p 38)) dx ex R hdx hex hr
  have e4 : (D 1 2).real t = m.D 1 2 := by rw [← hd]; rfl
  have e5 : (D 1 5).real t = m.D 1 5 := by rw [← hd]; rfl
  constructor
  · rw [← FreePlan.strip_eq]
    congr 1
    simp only [prepareU,mat_sub,mat_add,mat_scale,e1,backForm_at,expense_at,
      reserve_at,square_at,standard_row_at,standard_at,sRead_at,half_at,c_at,Bound.real_zero,
      Bound.real_mul,Bound.real_fraction,Int.cast_one,Int.cast_ofNat,hn,q,FreePlan.stripped,
      Raw.u_form hx hp hk]
    rfl
  · rw [← FreePlan.enlarge_eq]
    simp only [prepareU,mat_sub,mat_add,mat_scale,e1,backForm_at,expense_at,refund_at,e2,
      reserve_at,square_at,cross_at,standard_row_at,standard_at,sRead_at,half_at,c_at,
      Bound.real_zero,two_at_real,Bound.real_mul,Bound.real_fraction,Int.cast_one,Int.cast_ofNat,
      hn,hd,q,FreePlan.enlarged,FreePlan.stripped,Raw.u_form hx hp hk,g_row hx hp]
    rfl
  · simp only [prepareU,pair_at,vec_scale,vec_sub,e2,shifted_at,e4,e5,e3,sRead_at,
      half_at,c_at,Bound.real_mul,q,FreePlan.system,l_row hx hp,h_row hx hk]
    rfl
  · simp only [prepareU,two_at,Bound.real_sub,two_at_real]
    rfl
  · simp only [prepareU,upper_at,e4,e5]
    rfl
  · rfl
  rw [show q.ξ = freeCredit (x.real t) (z.real t) (vec t p 0) m.θ (vec t p 6) from rfl,
    freeCredit,mul_div_cancel₀ _ (sq_pos_of_pos hx).ne']
  simp only [prepareU,budget_at,hθ]
  rfl

end CQC.Cover.Boxes.Enclose
