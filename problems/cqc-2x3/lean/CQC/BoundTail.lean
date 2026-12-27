import CQC.BoundReverse
import CQC.BoundPlain

/-! The single reverse trial, with the height prescribed by
the exact cost identity and the measured-variance reserve. -/
noncomputable section
namespace CQC.Cover.Boxes.Enclose
open CQC.Cover.Grid Recorded CQC.Testing.Trial
variable {V : Zone}

def prepareT (p : ArrayAt V) (x z dx ex W θ : Bound V) (N D : Block V) : Plain V 1 :=
  let h := weight x z θ (p 2) (p 1)
  let L := standard V
  let m := tRead p
  let A := backForm m x (p 19) 0 (p 21) (p 22) (p 23) -
    (h*Bound.fraction 107 500) • square (L 0)
  let E := A + expense L z (p 2) (p 1) (p 3) -
    (Bound.fraction 1 1000000 : Bound V) • reserve V
  let F := refund L z (p 2) (p 1)
  ⟨E-N,E-N+F+D,![backRow m x z (p 20) (p 19) 0 dx ex W],![1]⟩

theorem prepareT_at (t : V.Domain) (p : ArrayAt V) (x z dx ex W θ : Bound V)
    (N D : Block V) (m : Atom) (hx : 0 < x.real t)
    (hn : mat t N = m.N) (hd : mat t D = m.D) (hθ : θ.real t = m.θ)
    (hdx : dx.real t = d (x.real t)) (hex : ex.real t = e (x.real t))
    (hw : W.real t = Vertical.W (z.real t^2) (x.real t^2)) :
    (prepareT p x z dx ex W θ N D).Agrees t
      ((tailCase (vec t p) (x.real t) (z.real t) m).system (z.real t)) := by
  have em := backRow_at t (tRead p) x z (p 20) (p 19) 0 dx ex W hdx hex hw
  simp only [Plain.Agrees,prepareT,mat_add,mat_sub,mat_scale,backForm_at,tRead_at,
    em,single_at,one_at,square_at,standard_row_at,standard_at,expense_at,refund_at,
    weight_at,reserve_at,hn,hd,hθ,Bound.real_zero,Bound.real_one,
    Bound.real_mul,Bound.real_fraction,Int.cast_one,Int.cast_ofNat,TailPlan.system,
    Raw.t_form hx,Raw.t_row hx]
  exact ⟨rfl,rfl,rfl,rfl⟩

end CQC.Cover.Boxes.Enclose
