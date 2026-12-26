import CQC.EdgeVariation

/-! Averaging the directional inequality preserves a uniform angular remainder. -/

noncomputable section
namespace CQC.Cover.Edge
open Set Filter Topology MeasureTheory
open CQC.MomentLift CQC.Hidden

theorem uniform_const (w : ℝ) : (∫ _ : UnitParam, w ∂law) = w := by simp

theorem avg_arg (X Y : ℝ) : (∫ θ, arg X Y θ ∂law) = X+Y/2 := by
  have h := unit_power 1
  simp only [pow_one,Nat.cast_one,one_add_one_eq_two] at h
  unfold arg
  rw [integral_add (integrable_const _)
    ((compact_int continuous_subtype_val).mul_const _),uniform_const,integral_mul_const,h]
  ring

theorem avg_square (X Y : ℝ) :
    (∫ θ, (arg X Y θ)^2 ∂law) = X^2+X*Y+Y^2/3 := by
  have h1 := unit_power 1
  have h2 := unit_power 2
  norm_num at h1 h2
  have e : (fun θ => (arg X Y θ)^2) =
      (fun θ : UnitParam => X^2+(2*X*Y)*θ.val + Y^2*θ.val^2) := by
    funext θ;unfold arg;ring
  have i : Integrable (fun θ : UnitParam => X^2+(2*X*Y)*θ.val) law :=
    compact_int (by fun_prop)
  rw [e, integral_add i ((compact_int (continuous_subtype_val.pow _)).const_mul _),
    integral_add (integrable_const _) ((compact_int continuous_subtype_val).const_mul _),
    uniform_const,integral_const_mul,integral_const_mul,h1,h2]
  ring

theorem av_scale (n : ℕ) (t Y : ℝ) : av n 0 t 0 Y = av n 0 t 0 1 * Y^n := by
  unfold av
  rw [← integral_mul_const]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro θ
  simp [term,arg,mul_pow,mul_assoc]

theorem integrated_piece {s t a : ℝ} (p : High s t)
    (ha : 0 ≤ a) (ha' : (1-s)*a ≤ 1/2) (X Y d : ℝ) :
    3/100*((X^2+X*Y+Y^2/3)/(1-s)^2) - 6/5*d^2 ≤
      av 2 s t X Y + 2*d*(av 1 s t X Y - a*(X+Y/2)) := by
  have h1 := term_int 1 p.pos.le p.2.1 p.2.2 X Y
  have h2 := term_int 2 p.pos.le p.2.1 p.2.2 X Y
  have h3 := compact_int (arg_cont X Y)
  have h4 := compact_int ((arg_cont X Y).pow 2)
  have i : Integrable (fun θ => (3/100)*((arg X Y θ)^2/(1-s)^2)) law :=
    (h4.div_const _).const_mul _
  have j : Integrable (fun θ => term 1 s t X Y θ - a*arg X Y θ) law :=
    h1.sub (h3.const_mul _)
  calc
    _ = ∫ θ, (3/100)*((arg X Y θ)^2/(1-s)^2) - (6/5)*d^2 ∂law := by
      rw [integral_sub i (integrable_const _),uniform_const,integral_const_mul,
        integral_div,avg_square]
    _ ≤ ∫ θ, term 2 s t X Y θ + (2*d)*(term 1 s t X Y θ - a*arg X Y θ) ∂law := by
      apply integral_mono (i.sub (integrable_const _)) (h2.add (j.const_mul _))
      intro θ
      have l := arg_down (s := s) p.2.1 θ
      have u := (arg_up (s := s) p.2.1 θ).trans_lt p.2.2
      have g := radial_piece (p.1.trans l) u (sub_le_sub_left l 1) ha ha' (arg X Y θ) d
      simp only [Pi.add_apply,Pi.sub_apply,term,second_moment (p.pos.trans_le l) u,
        first_moment (p.pos.trans_le l) u,pow_one]
      rw [div_pow] at g
      linarith only [g]
    _ = _ := by
      rw [integral_add h2 (j.const_mul _),integral_const_mul,
        integral_sub h1 (h3.const_mul _),integral_const_mul,avg_arg]
      rfl

end CQC.Cover.Edge
