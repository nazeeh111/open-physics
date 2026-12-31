import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The two determinant identity

All entries are amplitudes. The first eight are the coefficients of x
in computational order ABC, and the remaining eight are those of y.
The identity holds for commutative rings. The analytic bound uses the
complex field after choosing the phase making L03-L12 real.
-/
namespace QubitCapacity.Monogamy

variable {K : Type*} [CommRing K]

def det3 (a b c d e f g h i : K) : K :=
  a * (e*i-f*h) - b * (d*i-f*g) + c * (d*h-e*g)

def det4 (a b c d e f g h i j k l m n o p : K) : K :=
  a * det3 f g h j k l n o p - b * det3 e g h i k l m o p +
  c * det3 e f h i j l m n p - d * det3 e f g i j k m n o

def ab (a b c d e f g h i j k l m n o p : K) : K :=
  det4 a b i j c d k l e f m n g h o p

def ac (a b c d e f g h i j k l m n o p : K) : K :=
  det4 a c i k b d j l e g m o f h n p

/-- The contraction trace Tr(L J L J) for symmetric L with upper
triangle listed row by row, where J is the tensor square of epsilon. -/
def spinTrace (A B C D E F G H I J : K) : K :=
  2*A*J - 4*B*I - 4*C*G + 2*D^2 + 2*E*H + 2*F^2

/-- The exact determinant identity, with L = M + transpose M. -/
theorem identity (a b c d e f g h i j k l m n o p : K) :
    let A := 2*(a*m-e*i)
    let B := a*n-e*j + b*m-f*i
    let C := a*o-e*k + c*m-g*i
    let D := a*p-e*l + d*m-h*i
    let E := 2*(b*n-f*j)
    let F := b*o-f*k + c*n-g*j
    let G := b*p-f*l + d*n-h*j
    let H := 2*(c*o-g*k)
    let I := c*p-g*l + d*o-h*k
    let J := 2*(d*p-h*l)
    spinTrace A B C D E F G H I J - 2*(D-F)^2 =
      4*(ab a b c d e f g h i j k l m n o p +
         ac a b c d e f g h i j k l m n o p) := by
  simp only [spinTrace, ab, ac, det4, det3]
  ring

noncomputable section

def normSq (A B C D E F G H I J : ℂ) : ℝ :=
  Complex.normSq A + Complex.normSq E + Complex.normSq H + Complex.normSq J +
  2*(Complex.normSq B + Complex.normSq C + Complex.normSq D +
     Complex.normSq F + Complex.normSq G + Complex.normSq I)

/-- Ten nonnegative real squares measure the loss in the trace bound. -/
theorem trace_loss (A B C D E F G H I J : ℂ) :
    normSq A B C D E F G H I J - (spinTrace A B C D E F G H I J).re =
    ((A.re-J.re)^2+(A.im+J.im)^2) + ((E.re-H.re)^2+(E.im+H.im)^2) +
    2*((B.re+I.re)^2+(B.im-I.im)^2) + 2*((C.re+G.re)^2+(C.im-G.im)^2) +
    4*D.im^2 + 4*F.im^2 := by
  simp [normSq, spinTrace, Complex.normSq_apply, pow_two, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.sub_re]
  ring

theorem trace_bound (A B C D E F G H I J : ℂ) :
    (spinTrace A B C D E F G H I J).re ≤ normSq A B C D E F G H I J := by
  apply sub_nonneg.mp
  rw [trace_loss]
  linarith only [sq_nonneg (A.re-J.re), sq_nonneg (A.im+J.im),
    sq_nonneg (E.re-H.re), sq_nonneg (E.im+H.im),
    sq_nonneg (B.re+I.re), sq_nonneg (B.im-I.im),
    sq_nonneg (C.re+G.re), sq_nonneg (C.im-G.im),
    sq_nonneg D.im, sq_nonneg F.im]

theorem real_phase_bound (A B C D E F G H I J u v : ℂ)
    (h : (D-F).im = 0)
    (hdet : spinTrace A B C D E F G H I J - 2*(D-F)^2 = 4*(u+v)) :
    4*(u.re+v.re) ≤ normSq A B C D E F G H I J - 2*Complex.normSq (D-F) := by
  have he := congrArg Complex.re hdet
  have hs : ((D-F)^2).re = Complex.normSq (D-F) := by
    rw [pow_two, Complex.mul_re, Complex.normSq_apply, h]
    ring
  rw [Complex.sub_re, Complex.mul_re, hs, Complex.mul_re, Complex.add_re] at he
  norm_num at he
  linarith only [he, trace_bound A B C D E F G H I J]

end
end QubitCapacity.Monogamy
