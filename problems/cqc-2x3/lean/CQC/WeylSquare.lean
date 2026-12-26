import CQC.WeylRecords
import CQC.SmallRegion
import CQC.SmallCorners

/-! Arbitrary centered scores. No eigenvalue interval is imposed in the ten small-square comparisons. -/

noncomputable section
namespace CQC.Cover.Weyl.Square
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Testing CQC.Cover.Physical.Bloch CQC.Cover.Boundary CQC.Cover.Packed
open Letter

/-- Lift each score so its coordinates in capUnits have scale one. -/
def lift (w : Coeffs) : Coeffs :=
  ⟨w.p,fun j => 9/5*w.f j,fun j => 7/20*w.g j⟩

theorem lift_get (w : Coeffs) (s : Letter) (j : Slot s) :
    (lift w).get s j = prices s * w.get s j := by
  cases s <;> simp [Coeffs.get,lift,prices]

theorem lift_words (w : Coeffs) (t : List Letter) (f : List Index → ℂ) :
    sumWords address (lift w).get t f = price t * sumWords address w.get t f := by
  induction t generalizing f with
  | nil => simp [sumWords,price]
  | cons s t ih =>
    rw [sumWords,sumWords,price_step,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [lift_get,ih]
    ring

theorem lift_value (w : Coeffs) (t : List Letter) : (lift w).value t = price t*w.value t :=
  lift_words _ _ _

theorem lift_star {w : Coeffs} (h : w.symmetric) : (lift w).symmetric := by
  refine ⟨h.1,?_,?_⟩
  · intro j
    simp only [lift,h.2.1,map_mul,map_div₀,map_ofNat]
  intro j
  simp only [lift,h.2.2,map_mul,map_div₀,map_ofNat]

theorem lift_move (w : Coeffs) (s : Signs) (i : Index) :
    (s.act (lift w)).rotate i = lift ((s.act w).rotate i) := by
  simp only [lift,Signs.act,Coeffs.rotate]
  congr 1 <;> funext j <;> ring

theorem orbit_lift (w : Coeffs) (f : Coeffs → ℂ) :
    orbitSum f (lift w) = orbitSum (fun v => f (lift v)) w := by
  simp only [orbitSum,lift_move]

def Centered (w : Coeffs) : Prop :=
  w.symmetric ∧ w.value [T,T,U] = 0 ∧ w.value [T,T,V] = 0

theorem move (s : Signs) (i : Index) {w : Coeffs} (h : Centered w) :
    Centered ((s.act w).rotate i) := by
  refine ⟨Coeffs.rotate_symmetric (s.act_symmetric h.1) i,?_,?_⟩
  · rw [Coeffs.rotate_value,s.act_value,h.2.1]
  · rw [Coeffs.rotate_value,s.act_value,h.2.2]

theorem orbit_pos (f : Coeffs → ℂ) {w : Coeffs} (hw : Centered w)
    (h : ∀ v, Centered v → 0 ≤ (f v).re) : 0 ≤ (orbitSum f w).re := by
  simp only [orbitSum,Complex.re_sum]
  exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ =>
    sum_nonneg (fun _ _ => h _ (move _ _ hw))))

theorem scaled_trace (w : Coeffs) (t : List Letter) (m : ℤ) :
    evaluateTerms capUnits (lift w) (traceTerms t m) = (m:ℂ) * w.value (T::t) := by
  rw [trace_eval,lift_value,price_step,prices,one_mul,← mul_assoc,div_mul_cancel₀ _ (price_ne t)]

end CQC.Cover.Weyl.Square
end

/-! Bihomogeneity of the two ordered costs in the two readouts, including signed means. -/

noncomputable section
namespace CQC.Cover.Weyl.Square
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Testing CQC.Cover.Physical.Bloch CQC.Cover.Boundary CQC.Cover.Packed
open CQC.Testing.Trial

theorem sym_pair (A D : Mat B) (x z : ℝ) :
    symmProd (x • A) (z • D) = (x*z) • symmProd A D := by
  simp only [symmProd,Matrix.smul_mul,Matrix.mul_smul]
  module

theorem scale_bil (C M N : Mat B) (a b : ℝ) :
    bil C (a • M) (b • N) = a*b*bil C M N := by
  rw [bil_scale,bil_comm,bil_scale,bil_comm]
  ring

theorem scale_sym (C M N : Mat B) (a b : ℝ) :
    CQC.Testing.expect C (symmProd (a • M) (b • N)) =
      a*b*CQC.Testing.expect C (symmProd M N) := by
  rw [sym_pair,exp_scale]

theorem scale_sq (C A : Mat B) (r : ℝ) :
    square C (r • A) = r^2*square C A := scale_square _ _ _

theorem scale_J (A D : Mat B) (x z : ℝ) :
    testJ (x • A) (z • D) x z = (x*z) • testJ A D 1 1 := by
  rw [testJ,testJ,sym_pair]
  module

theorem pricing_scale (C A D : Mat B) (x z l g : ℝ) :
    smallPhi C (x • A) (z • D) x z l g = (x*z)^2 * smallPhi C A D 1 1 l g := by
  let J := testJ A D 1 1
  have p : z • (x • A) = (x*z) • A := by rw [smul_smul,mul_comm]
  have r : x • (z • D) = (x*z) • D := by rw [smul_smul]
  have f : (x*z) • J - g • ((x*z) • A) = (x*z) • (J-g • A) := by module
  simp only [smallPhi,scale_J,one_smul,p,r]
  rw [f,sym_pair,scale_bil,scale_bil,scale_sym,scale_bil,scale_sq,scale_sq,scale_sq]
  dsimp only [J]
  ring

theorem scale_normTrace (A : Mat B) (x : ℝ) :
    normTrace (x • A) = x^2*normTrace A := tr_scale _ _

theorem crossed_scale (C A D : Mat B) (x z : ℝ) :
    crossedPrice C (x • A) (z • D) x z = (x*z)^2 * crossedPrice C A D 1 1 := by
  simp only [crossedPrice,skewAt,skew_scale]
  ring

theorem traceprice_scale (C A D : Mat B) (x z : ℝ) :
    tracePrice C (x • A) (z • D) = (x*z)^2 * tracePrice C A D := by
  simp only [tracePrice,scale_normTrace,skewAt,skew_scale]
  ring

theorem score_scale (C A D : Mat B) (x z : ℝ) :
    scorePrice C (x • A) (z • D) x z = (x*z)^2 * scorePrice C A D 1 1 := by
  simp only [scorePrice,scale_sq]
  ring

theorem paired_scale (C A D : Mat B) (x z l g m h : ℝ) :
    pairedPrice C (x • A) (z • D) x z l g m h = (x*z)^2 * pairedPrice C A D 1 1 l g m h := by
  rw [pairedPrice,pairedPrice,pricing_scale,pricing_scale,crossed_scale,traceprice_scale]
  ring

end CQC.Cover.Weyl.Square
end

/-! Continuity of the signed estimates and removal of the nonzero-mean restrictions. -/

noncomputable section
namespace CQC.Cover.Weyl.Square
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Testing CQC.Cover.Physical.Bloch CQC.Cover.Boundary CQC.Cover.Packed
open Filter Topology CQC.Testing.Trial

variable {A D C : Mat B}

theorem scale_resolves {X : Frame B} {a : B → ℝ} (ha : Resolves A X a) (x : ℝ) :
    Resolves (x • A) X (fun i => x*a i) := by
  unfold Resolves at ha ⊢
  rw [Matrix.mul_smul,Matrix.smul_mul,ha]
  ext i j : 1
  simp only [diagR,Matrix.smul_apply,diagonal_apply,Complex.real_smul,Complex.ofReal_mul]
  split <;> simp

theorem cost_cont (C A D : Mat B) (l g : ℝ) {x z : ℝ → ℝ} (hx : Continuous x)
    (hz : Continuous z) :
    Continuous (fun r => smallPhi C A D (x r) (z r) l g) := by
  have hj : Continuous (fun r => testJ A D (x r) (z r)) := by
    exact (continuous_const.add (continuous_const.smul (hz.smul continuous_const))).add
      (continuous_const.smul (hx.smul continuous_const))
  have he : Continuous (fun r => z r • A) := hz.smul continuous_const
  have hp : Continuous (fun r => x r • D) := hx.smul continuous_const
  have pr {H K : ℝ → Mat B} (hh : Continuous H) (hk : Continuous K) :
      Continuous (fun r => symmProd (H r) (K r)) :=
    continuous_const.smul ((hh.matrix_mul hk).add (hk.matrix_mul hh))
  have ex {H : ℝ → Mat B} (hh : Continuous H) :
      Continuous (fun r => CQC.Testing.expect C (H r)) :=
    Complex.continuous_re.comp ((continuous_const.matrix_mul hh).matrix_trace)
  have sq {H : ℝ → Mat B} (hh : Continuous H) :
      Continuous (fun r => square C (H r)) := ex (hh.matrix_mul hh)
  have bl {H K : ℝ → Mat B} (hh : Continuous H) (hk : Continuous K) :
      Continuous (fun r => bil C (H r) (K r)) := by
    have tp {L M : ℝ → Mat B} (hl : Continuous L) (hm : Continuous M) :
        Continuous (fun r => (trace (qroot C*L r*qroot C*M r)).re) :=
      Complex.continuous_re.comp
        ((((continuous_const.matrix_mul hl).matrix_mul continuous_const).matrix_mul hm).matrix_trace)
    simp_rw [bil_formula]
    exact ((ex ((hh.matrix_mul hk).add (hk.matrix_mul hh))).add
      (continuous_const.mul ((tp hh hk).add (tp hk hh)))).div_const _
  exact ((((((continuous_const.mul (bl continuous_const (pr continuous_const hj))).add
    (continuous_const.mul (bl hp hj))).add (continuous_const.mul (ex (pr he hj)))).add
    (continuous_const.mul (bl hp he))).sub (continuous_const.mul (sq hj))).sub
    (continuous_const.mul (sq he))).sub
      (continuous_const.mul (sq (hj.sub (continuous_const.smul he))))

theorem pair_cont (C A D : Mat B) (l g m h : ℝ) {x z : ℝ → ℝ} (hx : Continuous x)
    (hz : Continuous z) :
    Continuous (fun r => pairedPrice C A D (x r) (z r) l g m h) := by
  have hc : Continuous (fun r => crossedPrice C A D (x r) (z r)) :=
    ((hz.pow 2).mul continuous_const).add ((hx.pow 2).mul continuous_const)
  exact ((((cost_cont C A D l g hx hz).add (cost_cont C D A m h hz hx)).div_const _).add
    (continuous_const.mul hc)).add continuous_const

theorem approach {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, t ≠ 0 → f t ≤ g t) (t : ℝ) : f t ≤ g t := by
  by_cases ht : t = 0
  · subst t
    apply le_of_tendsto_of_tendsto (hf.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
      (hg.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact h u (ne_of_gt hu)
  exact h t ht

theorem extend_means (C A D : Mat B) (l g m h : ℝ)
    (e : ∀ x z : ℝ, x ≠ 0 → z ≠ 0 → scorePrice C A D x z/2000 ≤ pairedPrice C A D x z l g m h)
    (x z : ℝ) : scorePrice C A D x z/2000 ≤ pairedPrice C A D x z l g m h := by
  have cs {x z : ℝ → ℝ} (hx : Continuous x) (hz : Continuous z) :
      Continuous (fun r => scorePrice C A D (x r) (z r)/2000) :=
    (((hz.pow 2).mul continuous_const).add ((hx.pow 2).mul continuous_const)).div_const _
  apply approach (cs continuous_id (continuous_const (y := z)))
    (pair_cont C A D l g m h continuous_id (continuous_const (y := z))) _ x
  intro y hy
  apply approach (cs (continuous_const (y := y)) continuous_id)
    (pair_cont C A D l g m h (continuous_const (y := y)) continuous_id) _ z
  exact fun t ht => e y t hy ht

end CQC.Cover.Weyl.Square
end

/-! A single value of both means suffices, including the cases where either mean vanishes. -/

noncomputable section
namespace CQC.Cover.Weyl.Square
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Testing CQC.Cover.Physical.Bloch CQC.Cover.Boundary CQC.Cover.Packed
open CQC.Testing.Trial

def UnitMean (i j : Fin 4) := ∀ (C U V : Mat B), C.PosSemidef → trace C = 1 →
  CQC.Testing.expect C U = 0 → CQC.Testing.expect C V = 0 →
  ∀ (X Y : Frame B) (a b : B → ℝ), unbiased X Y → Resolves U X a → Resolves V Y b →
    scorePrice C U V 1 1/2000 ≤ pairedPrice C U V 1 1
      (vertexL i) (vertexG i) (vertexL j) (vertexG j)

theorem unit_implies (h : ∀ i j, j ≤ i → UnitMean i j) : SmallChecks := by
  intro i j hij X Y hp C hc ht a b x z
  intro A D hu hv
  refine extend_means C A D _ _ _ _ ?_ x z
  intro s t hs ht'
  have ha : CQC.Testing.expect C (s⁻¹ • A) = 0 := by rw [exp_scale,hu,mul_zero]
  have hd : CQC.Testing.expect C (t⁻¹ • D) = 0 := by rw [exp_scale,hv,mul_zero]
  have h1 := h i j hij C _ _ hc ht ha hd X Y _ _ hp
    (scale_resolves (likelihood_resolves X a) s⁻¹)
    (scale_resolves (likelihood_resolves Y b) t⁻¹)
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (s*t))
  rw [← mul_div_assoc,← score_scale,← paired_scale,
    smul_inv_smul₀ hs,smul_inv_smul₀ ht'] at h2
  exact h2

end CQC.Cover.Weyl.Square
end

/-! Expanding noncommutative real linear combinations under bilinear trace forms. -/

noncomputable section
namespace CQC.Cover.Weyl.Square
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Testing CQC.Cover.Physical.Bloch CQC.Cover.Boundary CQC.Cover.Packed
open Letter CQC.Testing.Trial

inductive Expr
| term (l : List Letter)
| sum (a b : Expr)
| scaled (c : ℝ) (a : Expr)
| times (a b : Expr)

namespace Expr

def mat (P A D : Mat B) : Expr → Mat B
  | term l => eval P A D l
  | sum a b => mat P A D a + mat P A D b
  | scaled c a => c • mat P A D a
  | times a b => mat P A D a * mat P A D b

def distribute : Expr → (List Letter → ℂ) → ℂ
  | term l, f => f l
  | sum a b, f => distribute a f + distribute b f
  | scaled c a, f => (c:ℂ) * distribute a f
  | times a b, f => distribute a (fun s => distribute b (fun t => f (s++t)))

def jordan (a b : Expr) := scaled (1/2) (sum (times a b) (times b a))
def sub (a b : Expr) := sum a (scaled (-1) b)
def linear (f : Mat B → ℂ) :=
  (∀ u v, f (u+v) = f u + f v) ∧ (∀ (c : ℝ) (u : Mat B), f (c • u) = (c:ℂ) * f u)

variable (P A D : Mat B) {f : Mat B → ℂ}

theorem mat_jordan (a b : Expr) :
    mat P A D (jordan a b) = symmProd (mat P A D a) (mat P A D b) := rfl

theorem mat_sub (a b : Expr) :
    mat P A D (sub a b) = mat P A D a - mat P A D b := by
  rw [sub,mat,mat,neg_one_smul,sub_eq_add_neg]

theorem linear.left (h : linear f) (M : Mat B) : linear (fun u => f (M*u)) := by
  exact ⟨fun u v => by simp only [Matrix.mul_add,h.1],fun c u => by simp only [Matrix.mul_smul,h.2]⟩

theorem linear.right (h : linear f) (M : Mat B) : linear (fun u => f (u*M)) := by
  exact ⟨fun u v => by simp only [Matrix.add_mul,h.1],fun c u => by simp only [Matrix.smul_mul,h.2]⟩

theorem eval_append (u v : List Letter) :
    eval P A D (u++v) = eval P A D u * eval P A D v := by
  simp only [eval,List.map_append,List.prod_append]

theorem linear.apply (h : linear f) (a : Expr) :
    f (mat P A D a) = distribute a (fun l => f (eval P A D l)) := by
  induction a generalizing f with
  | term => rfl
  | sum a b ha hb => rw [mat,h.1,ha h,hb h,distribute]
  | scaled c a ha => rw [mat,h.2,ha h,distribute]
  | times a b ha hb =>
    rw [mat,distribute]
    refine (ha (h.right (mat P A D b))).trans ?_
    apply congrArg (distribute a)
    funext s
    simp only [eval_append]
    exact hb (h.left (eval P A D s))

def two (a b : Expr) (f : List Letter → List Letter → ℂ) :=
  distribute a (fun l => distribute b (f l))

theorem expand_two (f : Mat B → Mat B → ℂ) (hl : ∀ m, linear (fun n => f n m))
    (hr : ∀ n, linear (f n)) (a b : Expr) {g : List Letter → List Letter → ℂ}
    (hg : ∀ l t, f (eval P A D l) (eval P A D t) = g l t) :
    f (mat P A D a) (mat P A D b) = two a b g := by
  refine ((hl (mat P A D b)).apply P A D a).trans ?_
  apply congrArg (distribute a)
  funext s
  rw [(hr _).apply P A D b]
  exact congrArg _ (funext (hg s))

end Expr

end CQC.Cover.Weyl.Square
end

/-! Real expectation and polarization as evaluations of complex trace words. -/

noncomputable section
namespace CQC.Cover.Weyl.Square
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Testing CQC.Cover.Physical.Bloch CQC.Cover.Boundary CQC.Cover.Packed
open Letter CQC.Testing.Trial

def ent (w : Coeffs) (t : List Letter) := w.value t / 2

def direct (w : Coeffs) (s t : List Letter) := ent w ([T,T] ++ s ++ t)
def through (w : Coeffs) (s t : List Letter) := ent w ([T] ++ s ++ [T] ++ t)

def paired (w : Coeffs) (s t : List Letter) :=
  (direct w s t + direct w t s + 2*(through w s t + through w t s))/6

def traceR (M : Mat B) : ℂ := ((trace M).re : ℂ)/3

theorem trace_linear : Expr.linear traceR := by
  constructor
  · intro u v
    simp only [traceR,trace_add,Complex.add_re,Complex.ofReal_add,add_div]
  intro c u
  rw [traceR,traceR,trace_smul,Complex.smul_re,smul_eq_mul,Complex.ofReal_mul,mul_div_assoc]

variable {P A D C : Mat B} {w : Coeffs}

theorem representation (h : w.represents P A D) (t : List Letter) :
    traceR (eval P A D t) = ent w t := by
  rw [traceR,ent,valuation h,eval]
  ring

theorem direct_eval (h : w.represents P A D) (s t : List Letter) :
    traceR (P*P*(eval P A D s * eval P A D t)) = direct w s t := by
  have he := representation h ([T,T] ++ s ++ t)
  rw [Expr.eval_append,Expr.eval_append] at he
  have hp : eval P A D [T,T] = P*P := by simp [eval,triple]
  rw [hp,Matrix.mul_assoc (P*P)] at he
  exact he

theorem through_eval (h : w.represents P A D) (s t : List Letter) :
    traceR (P*eval P A D s*P*eval P A D t) = through w s t := by
  have he := representation h ([T] ++ s ++ [T] ++ t)
  have hp : eval P A D [T] = P := by simp [eval,triple]
  rw [Expr.eval_append,Expr.eval_append,Expr.eval_append,hp] at he
  exact he

theorem bil_eval (h : w.represents (qroot C) A D) (hc : C.PosSemidef)
    (s t : List Letter) :
    (bil C (eval (qroot C) A D s) (eval (qroot C) A D t):ℂ)/3 = paired w s t := by
  rw [paired,← direct_eval h,← direct_eval h,← through_eval h,← through_eval h,qroot_square hc,
    bil_formula]
  simp only [CQC.Testing.expect,Matrix.mul_add,traceR,trace_add,Complex.add_re,
    Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_ofNat]
  ring

theorem bil_linear (C M : Mat B) : Expr.linear (fun N => (bil C M N:ℂ)/3) := by
  constructor
  · intro u v
    simp only [bil_add,Complex.ofReal_add,add_div]
  intro c u
  simp only [bil_scale,Complex.ofReal_mul,mul_div_assoc]

theorem exp_two (h : w.represents (qroot C) A D) (hc : C.PosSemidef) (a b : Expr) :
    a.two b (direct w) =
    (CQC.Testing.expect C (a.mat (qroot C) A D * b.mat (qroot C) A D):ℂ)/3 := by
  symm
  apply Expr.expand_two (qroot C) A D (fun m n => traceR (C*(m*n)))
  · exact fun m => (trace_linear.left C).right m
  · exact fun n => (trace_linear.left C).left n
  exact fun s t => by rw [← direct_eval h,qroot_square hc]

theorem bil_two (h : w.represents (qroot C) A D) (hc : C.PosSemidef) (a b : Expr) :
    a.two b (paired w) =
    (bil C (a.mat (qroot C) A D) (b.mat (qroot C) A D):ℂ)/3 := by
  symm
  refine Expr.expand_two _ _ _ (fun m n => (bil C m n:ℂ)/3) ?_ (bil_linear C) a b (bil_eval h hc)
  intro m
  simp_rw [fun n => bil_comm C n m]
  exact bil_linear C m

end CQC.Cover.Weyl.Square
end

/-! Both ordered small-square prices at unit means, with the original four vertex parameters. -/

noncomputable section
namespace CQC.Cover.Weyl.Square
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Testing CQC.Cover.Physical.Bloch CQC.Cover.Boundary CQC.Cover.Packed
open Letter CQC.Testing.Trial

def test (a b : Expr) :=
  Expr.sum (.sum (.scaled (94/1000) (a.jordan b)) (.scaled (193/1000) a)) (.scaled (204/1000) b)

def reading (w : Coeffs) (a b : Expr) := a.two b (direct w)
def simpson (w : Coeffs) (a b : Expr) := a.two b (paired w)
def symmetric (w : Coeffs) (a b : Expr) := (reading w a b + reading w b a)/2

def oriented (w : Coeffs) (a b : Expr) (l g : ℝ) : ℂ :=
  let j := test a b
  let r := j.sub (.scaled g a)
  2*simpson w b (a.jordan j) + 2*l*simpson w b j + 2*symmetric w a j +
  2*MomentCost.c l g * simpson w b a - 7/5*reading w j j - MomentCost.fee g*reading w a a -
  60/17*reading w r r

theorem test_mat (P A D : Mat B) (a b : Expr) :
    (test a b).mat P A D = testJ (a.mat P A D) (b.mat P A D) 1 1 := by
  rw [test,Expr.mat,Expr.mat,Expr.mat,Expr.mat,Expr.mat,Expr.mat_jordan,testJ,
      one_smul,one_smul]

variable {A D C : Mat B} {w : Coeffs}

theorem symmetric_eval (h : w.represents (qroot C) A D) (hc : C.PosSemidef) (a b : Expr) :
    symmetric w a b =
      (CQC.Testing.expect C (symmProd (a.mat (qroot C) A D) (b.mat (qroot C) A D)):ℂ)/3 := by
  rw [symmetric,reading,reading,exp_two h hc,exp_two h hc,symmProd,exp_scale,exp_add]
  push_cast
  ring

theorem oriented_eval (h : w.represents (qroot C) A D) (hc : C.PosSemidef) (a b : Expr)
    (l g : ℝ) : oriented w a b l g =
      (smallPhi C (a.mat (qroot C) A D) (b.mat (qroot C) A D) 1 1 l g:ℂ)/3 := by
  simp only [oriented,symmetric_eval h hc,simpson,reading,bil_two h hc,exp_two h hc,
    Expr.mat_jordan,Expr.mat_sub,Expr.mat, test_mat,smallPhi,one_smul,square]
  push_cast
  ring

def first : Expr := .term [U]
def second : Expr := .term [V]

theorem mat_first (P A D : Mat B) : first.mat P A D = A := by
  simp [first,Expr.mat,eval,triple]

theorem mat_second (P A D : Mat B) : second.mat P A D = D := by
  simp [second,Expr.mat,eval,triple]

theorem ordered_U (h : w.represents (qroot C) A D) (hc : C.PosSemidef) (l g : ℝ) :
    oriented w first second l g = (smallPhi C A D 1 1 l g : ℂ)/3 := by
  rw [oriented_eval h hc,mat_first,mat_second]

theorem ordered_V (h : w.represents (qroot C) A D) (hc : C.PosSemidef) (l g : ℝ) :
    oriented w second first l g = (smallPhi C D A 1 1 l g : ℂ)/3 := by
  rw [oriented_eval h hc,mat_first,mat_second]

end CQC.Cover.Weyl.Square
end

/-! The homogeneous trace polynomial and the exact ten sufficient inequalities for the small square. -/

noncomputable section
namespace CQC.Cover.Weyl.Square
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Testing CQC.Cover.Physical.Bloch CQC.Cover.Boundary CQC.Cover.Packed
open Letter

def skewTerm (w : Coeffs) (s : Letter) :=
  direct w [s] [s] - through w [s] [s]

def correction (w : Coeffs) :=
  485/100 * (skewTerm w U + skewTerm w V) +
  99/1000 * (ent w [V,V] * skewTerm w U + ent w [U,U] * skewTerm w V) -
  (direct w [U] [U] + direct w [V] [V])/2000

def target (i j : Fin 4) (w : Coeffs) :=
  ent w [T,T] * ((oriented w first second (vertexL i) (vertexG i) +
    oriented w second first (vertexL j) (vertexG j))/2 + correction w)

variable {A D C : Mat B} {w : Coeffs}

theorem ent_unit (h : w.represents (qroot C) A D) (hc : C.PosSemidef)
    (ht : trace C = 1) :
    ent w [T,T] = 1/3 := by
  rw [← representation h]
  simp [eval,triple,traceR,qroot_square hc,ht]

theorem skew_lemma (h : w.represents (qroot C) A D) (hc : C.PosSemidef)
    {s : Letter} {H : Mat B} (he : eval (qroot C) A D [s] = H) :
    skewTerm w s = (skewAt C H:ℂ)/3 := by
  rw [skewTerm,← direct_eval h,← through_eval h,qroot_square hc,he,skewAt,skew,
    CQC.Testing.expect,traceR,traceR,Complex.ofReal_sub,sub_div]

theorem correction_eval (h : w.represents (qroot C) A D) (hc : C.PosSemidef) :
    correction w = ((485/100*crossedPrice C A D 1 1 + 99/1000*tracePrice C A D -
      scorePrice C A D 1 1/2000 : ℝ):ℂ)/3 := by
  have hu : eval (qroot C) A D [U] = A := mat_first _ _ _
  have hv : eval (qroot C) A D [V] = D := mat_second _ _ _
  have hun : ent w [U,U] = (normTrace A:ℂ) := by
    rw [← representation h,traceR,normTrace]
    simp [eval,triple]
  have hvn : ent w [V,V] = (normTrace D:ℂ) := by
    rw [← representation h,traceR,normTrace]
    simp [eval,triple]
  rw [correction,skew_lemma h hc hu,skew_lemma h hc hv,hun,hvn,← direct_eval h,
    ← direct_eval h,qroot_square hc,hu,hv,crossedPrice,tracePrice,scorePrice]
  unfold traceR square CQC.Testing.expect
  push_cast
  ring

theorem target_eq (h : w.represents (qroot C) A D) (hc : C.PosSemidef)
    (ht : trace C = 1) (i j : Fin 4) :
    target i j w = ((pairedPrice C A D 1 1 (vertexL i) (vertexG i) (vertexL j) (vertexG j) -
      scorePrice C A D 1 1/2000:ℝ):ℂ)/9 := by
  rw [target,ent_unit h hc ht,ordered_U h hc,ordered_V h hc,correction_eval h hc,pairedPrice]
  push_cast
  ring

def Suffices (i j : Fin 4) := ∀ w, Centered w → 0 ≤ (target i j w).re

theorem Suffices.unit {i j : Fin 4} (q : Suffices i j) : UnitMean i j := by
  intro C U V hc ht hu hv X Y a b hp ha hb
  obtain ⟨_,w,_,hs,he,_⟩ := expansion hp (qroot_star hc) ha hb
  have cross := center_coeff he (by rwa [qroot_square hc]) (by rwa [qroot_square hc])
  have h := q w ⟨hs,cross⟩
  rw [target_eq he hc ht] at h
  norm_num [Complex.div_re] at h
  linarith only [h]

theorem ten (h : ∀ i j, j ≤ i → Suffices i j) : SmallChecks :=
  unit_implies (fun i j hij => (h i j hij).unit)

end CQC.Cover.Weyl.Square
end
