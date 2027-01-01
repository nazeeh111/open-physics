import Std

/-!
# The sharp wall inequality in adapted orthonormal coordinates

The normal is the third basis vector and y = (t,0,z). The theorem
`exhaustive` covers the ten symmetric components subject to the three
trace constraints. The theorem `coordinates` verifies the contractions.
Choosing the adapted orthonormal frame is the only geometric step left
outside this algebraic statement.

For z ≠ 1, set x = t/(1-z) and s = (1-z²-t²)/(1-z)². Then
m = x²+s = (1+z)/(1-z). This includes z = -1. The proof is exact
over any ordered field with a positive square root q of 10. It never
appeals to a density or continuity argument.

The congruence `change` clears the denominator. After separating the
even and odd parts, completing squares reduces the claim to signs of
seven leading principal minors. Factoring a common power of 1+m leaves
polynomials in x² and s, checked by ring identities and Horner's rule.
Finally `witness` produces a counterexample on the unit circle for
every smaller coefficient. See `sharp` for the equivalence.
-/

namespace Wall

set_option maxRecDepth 8000
set_option maxHeartbeats 500000
open Lean.Grind
open OrderedRing

universe u
section Ring
variable {K : Type u} [CommRing K]

/-- Coordinates in a basis with normal e₃ and y=(t,0,z).
The components, in order, are 111,122,113,223,112,222,123. The
three entries with two specified 3's are forced by zero trace. -/
structure Cubic (K : Type u) where
  a : K
  b : K
  p : K
  d : K
  e : K
  f : K
  g : K

/-- Squared norm of the full array, with permutation multiplicities. -/
def normSq (H : Cubic K) : K :=
  H.a^2 + 3*H.b^2 + 3*H.p^2 + 3*H.d^2 + 3*H.e^2 + H.f^2 + 6*H.g^2
    + 3*(H.a+H.b)^2 + 3*(H.e+H.f)^2 + (H.p+H.d)^2

/-- Third row of the Gram matrix, evaluated on e₃. -/
def r₃₃ (H : Cubic K) : K :=
  H.p^2+H.d^2+(H.p+H.d)^2+2*((H.a+H.b)^2+(H.e+H.f)^2+H.g^2)

/-- Third row of the Gram matrix, evaluated on e₁. -/
def r₃₁ (H : Cubic K) : K :=
  H.p*H.a + H.d*H.b + (H.a+H.b)*(H.p+H.d)
    + 2*(H.g*H.e - (H.a+H.b)*H.p - (H.e+H.f)*H.g)

/-- The contraction with F(y)−F(ν). Its trace term vanishes. -/
def jump (H : Cubic K) (t z : K) : K :=
  H.p*t^2 - 2*(H.a+H.b)*t*z + (H.p+H.d)*(1-z^2)

/-- The right side minus the left side in (2.1), multiplied by 45.
Here k is 45 times the candidate coefficient. -/
def gap (k : K) (H : Cubic K) (t z : K) : K :=
  (1-z)*(180*(z*r₃₃ H+t*r₃₁ H) + k*(1-z)*normSq H) - 45*(jump H t z)^2

/-- A symmetric matrix in the order xx, yy, zz, xy, xz, yz. -/
structure Slice (K : Type u) where
  xx : K
  yy : K
  zz : K
  xy : K
  xz : K
  yz : K

def Slice.dot (U V : Slice K) : K :=
  U.xx*V.xx + U.yy*V.yy + U.zz*V.zz + 2*(U.xy*V.xy + U.xz*V.xz + U.yz*V.yz)

def Slice.trace (U : Slice K) : K := U.xx + U.yy + U.zz

def slice₁ (H : Cubic K) : Slice K := ⟨H.a, H.b, -H.a-H.b, H.e, H.p, H.g⟩
def slice₂ (H : Cubic K) : Slice K := ⟨H.e, H.f, -H.e-H.f, H.b, H.g, H.d⟩
def slice₃ (H : Cubic K) : Slice K := ⟨H.p, H.d, -H.p-H.d, H.g, -H.a-H.b, -H.e-H.f⟩

/-- The three slices are trace-free and realize the claimed Gram entries.
An arbitrary scalar shift of the diagonal, including the one in F,
does not affect the contraction. -/
theorem coordinates (H : Cubic K) (t z shift : K) :
    (slice₁ H).trace = 0 ∧ (slice₂ H).trace = 0 ∧ (slice₃ H).trace = 0 ∧
    normSq H = (slice₁ H).dot (slice₁ H) + (slice₂ H).dot (slice₂ H) +
      (slice₃ H).dot (slice₃ H) ∧
    r₃₁ H = (slice₃ H).dot (slice₁ H) ∧ r₃₃ H = (slice₃ H).dot (slice₃ H) ∧
    jump H t z = (slice₃ H).dot ⟨t^2+shift, shift, z^2-1+shift, 0, t*z, 0⟩ := by
  simp only [Slice.trace, Slice.dot, slice₁, slice₂, slice₃, normSq, r₃₁, r₃₃, jump]
  repeat' first | constructor | grind only

/-- Every symmetric cubic with the indicated trace equations has these
three slices. The ten components are given in sorted index order. -/
theorem exhaustive (a b c d e f g h i j : K) (ha : a+d+f=0)
    (hb : b+g+i=0) (hc : c+h+j=0) :
    ∃ H : Cubic K, slice₁ H = ⟨a,d,f,b,c,e⟩ ∧ slice₂ H = ⟨b,g,i,d,e,h⟩ ∧
      slice₃ H = ⟨c,h,j,e,f,i⟩ := by
  refine ⟨⟨a,d,c,h,b,g,e⟩, ?_⟩
  have hf : f = -a-d := by grind
  have hi : i = -b-g := by grind
  have hj : j = -c-h := by grind
  rw [hf, hi, hj]
  exact ⟨rfl, rfl, rfl⟩

/-! ## The two quadratic forms -/

private def det₃ (a b c d e f : K) : K :=
  a*d*f + 2*b*c*e - a*e^2 - d*c^2 - f*b^2

private def det₄ (a b c d e f g h i j : K) : K :=
  a * det₃ e f g h i j - b^2*(h*j-i^2) - c^2*(e*j-g^2) - d^2*(e*h-f^2)
    - 2*b*c*(g*i-f*j) - 2*b*d*(f*i-g*h) - 2*c*d*(f*g-e*i)

private def form₃ (a b c d e f x y z : K) : K :=
  a*x^2 + 2*b*x*y + 2*c*x*z + d*y^2 + 2*e*y*z + f*z^2

private def form₄ (a b c d e f g h i j x y z w : K) : K :=
  a*x^2 + 2*x*(b*y+c*z+d*w) + form₃ e f g h i j y z w

-- For each polynomial write u = x² and m = u+s.
-- The coefficient 25+2q equals 45 times the sharp constant divided by two.
private def m (x s : K) := x^2+s
private def rad (x s : K) := 1+m x s
private def A (q x s : K) := 90*(m x s-1)+4*(25+2*q)
private def B (q x s : K) := 90*(m x s-1)+3*(25+2*q)
private def C (q x s : K) := 90*(m x s-1)+6*(25+2*q)
private def E (q x s : K) := 45*(m x s-1)+25+2*q
private def W (x s : K) := x*(1-m x s)
private def Z (x s : K) := x^2+m x s

private def e₁ (q x s : K) := (rad x s)^2 * A q x s - 90 * (W x s)^2
private def e₂ (q x s : K) := (rad x s)^2 * B q x s - 90 * (W x s)^2
private def e₃ (x s : K) := -90 * W x s * Z x s
private def e₄ (x s : K) := (rad x s)^2 * (45*x) - 90 * W x s * m x s
private def e₅ (q x s : K) := (rad x s)^2 * C q x s - 90 * (W x s)^2
private def e₆ (x s : K) := (rad x s)^2 * (-(45*x)) - 90 * W x s * Z x s
private def e₇ (x s : K) := (rad x s)^2 * (2*(45*x)) - 90 * W x s * m x s
private def e₈ (q x s : K) := (rad x s)^2 * A q x s - 90 * (Z x s)^2
private def e₉ (q x s : K) := (rad x s)^2 * E q x s - 90 * m x s * Z x s
private def e₁₀ (q x s : K) := (rad x s)^2 * A q x s - 90 * (m x s)^2

private def evenForm (q x s : K) (H : Cubic K) : K :=
  form₄ (e₁ q x s) (e₂ q x s) (e₃ x s) (e₄ x s) (e₅ q x s)
    (e₆ x s) (e₇ x s) (e₈ q x s) (e₉ q x s) (e₁₀ q x s) H.a H.b H.p H.d

private def oddForm (q x s : K) (H : Cubic K) : K :=
  form₃ (C q x s) (B q x s) 0 (A q x s) (-90*x) (C q x s) H.e H.f H.g

private def linear (x s : K) (H : Cubic K) : K :=
  H.p*x^2 + (H.p+H.d)*m x s + (H.a+H.b)*W x s

private def scaled (k x s : K) (H : Cubic K) : K :=
  (rad x s)^2 * (90*(m x s-1)*r₃₃ H + 180*x*r₃₁ H + k*normSq H)
    - 180*(linear x s H)^2

private theorem parity (q x s : K) (H : Cubic K) :
    scaled (50+4*q) x s H =
    2*(evenForm q x s H + (rad x s)^2 * oddForm q x s H) := by
  unfold scaled evenForm oddForm form₄ form₃ linear r₃₁ r₃₃ normSq
  unfold e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ W Z A B C E
  grind only

private theorem change (k t z x s : K) (H : Cubic K)
    (ht : (1-z)*x=t) (hz : (1-z)*m x s=1+z) :
    4 * gap k H t z = (1-z)^4 * scaled k x s H := by
  have hj : jump H t z = (1-z)^2 * linear x s H := by
    unfold jump linear W
    grind only
  have h₁ : (1-z) * rad x s = 2 := by unfold rad; grind only
  unfold gap scaled
  rw [hj]
  grind only

/-! ## Rank-one updates and polynomial certificates

The even matrix is r times a sparse symmetric matrix minus 90 times
the outer product of (w,w,z,y). The next two identities expose the
factor r^(n-1) before substituting r = (1+m)². This keeps every
coefficient check small enough for ordinary polynomial arithmetic.
-/

private def rem₃ (a b c v w z r : K) : K :=
  r*a*(a*c-b^2-v^2) - 90*((a*c-b^2)*z^2 +
    (a*(a-2*b+c)-v^2)*w^2 + 2*(a-b)*v*w*z)

private theorem split₃ (a b c v w z r : K) :
    det₃ (r*a-90*w^2) (r*b-90*w^2) (-90*w*z) (r*c-90*w^2)
         (r*(-v)-90*w*z) (r*a-90*z^2) = r^2 * rem₃ a b c v w z r := by
  unfold det₃ rem₃
  grind only

private theorem coeff₃ (q x s : K) (hq : q^2=10) :
    rem₃ (A q x s) (B q x s) (C q x s) (45*x) (W x s) (Z x s) ((rad x s)^2) =
      72150+15600*q + s*(379650+180600*q + s*(1265100+309000*q +
        s*(1045350+214200*q + s*(810000+64800*q)))) +
       x^2*(211800+85200*q + s*(1414650+522600*q + s*(2806200+563400*q +
        s*(2247750+194400*q))) +
       x^2*(41550+127200*q + s*(1504350+435600*q + s*(2065500+194400*q)) +
       x^2*((86400*q-256500)+s*(627750+64800*q)))) := by
  unfold rem₃ A B C W Z rad m
  grind only

/-- Fourth minor after extracting the common factor (1+m)^6. -/
private def rem₄ (a b c e v w y z r : K) : K :=
  let i := a*c-b^2
  let j := a^2-e^2
  r*(i*j - v^2*(5*a^2-4*a*b+a*c+4*a*e-2*b*e) + v^4)
  - 90*(i*(a*(y^2+z^2)-2*e*y*z)+j*(a+c-2*b)*w^2)
  + 180*v*w*((2*a^2-3*a*b+a*c+a*e-b*e-v^2)*y +
              (-a^2+a*b-2*a*e+3*b*e-c*e-v^2)*z)
  + 90*v^2*(2*(a+e)*w^2+a*y^2+2*(2*a-b)*y*z+(4*a-4*b+c)*z^2)

private theorem split₄ (a b c e v w y z r : K) :
    det₄ (r*a-90*w^2) (r*b-90*w^2) (-90*w*z) (r*v-90*w*y) (r*c-90*w^2)
         (r*(-v)-90*w*z) (r*(2*v)-90*w*y) (r*a-90*z^2) (r*e-90*y*z)
         (r*a-90*y^2) = r^3 * rem₄ a b c e v w y z r := by
  unfold det₄ det₃ rem₄
  grind only

private theorem coeff₄ (q x s : K) (hq : q^2=10) :
    rem₄ (A q x s) (B q x s) (C q x s) (E q x s) (45*x)
      (W x s) (m x s) (Z x s) ((rad x s)^2) =
    ((2164500+468000*q) + s*((22095000+7348500*q) + s*((71402625+26698500*q) +
    s*((102957750+28201500*q) + s*((83845125+21586500*q) + s*(54675000+4374000*q))))) +
    x^2*((11713500+2178000*q) + s*((79065000+29596500*q) + s*((197849250+66717000*q) +
    s*((227387250+61843500*q) + s*(169492500+17496000*q)))) +
    x^2*((16933500+2952000*q)+s*((89518500+36112500*q)+s*((170434125+58927500*q) +
    s*(180427500+26244000*q))) +
    x^2*((7384500+1242000*q)+s*((26892000+18670500*q)+s*(71077500+17496000*q)) +
    x^2*s*(5467500+4374000*q))))) := by
  unfold rem₄ rad W Z A B C E m
  grind only

/-- A pencil of even cubics that obstructs every smaller coefficient. -/
def witness (q x : K) : Cubic K :=
  ⟨9*x, (3*q-12)*x, -7-2*q, 14-5*q, 0, 0, 0⟩

private theorem witness_value (k q x : K) (hq : q^2=10) :
    scaled k x 0 (witness q x) =
      (2536*q-3580)*x^4 + (12280+14792*q)*x^2 + (5776*q-6820)
      - (50+4*q-k)*(1+x^2)^2*((1080-270*q)*x^2+(2144-434*q)) := by
  simp only [scaled, linear, rad, W, m, normSq, r₃₃, r₃₁, witness]
  grind only

/-! ## Completing squares and certifying the signs -/

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

private theorem unscale {a t : K} (ha : 0 < a) (h : 0 ≤ a*t) : 0 ≤ t := by
  rcases mul_nonneg_iff.mp h with h | h <;> grind

private theorem sum_pos {a b : K} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a+b := by grind
private theorem nn {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a+b := by grind

private theorem psd₂ {a b c : K} (ha : 0 < a) (hd : 0 < a*c-b^2)
    (x y : K) : 0 ≤ a*x^2 + 2*b*x*y + c*y^2 := by
  apply unscale ha
  rw [show a*(a*x^2 + 2*b*x*y + c*y^2) =
    (a*x+b*y)^2 + (a*c-b^2)*y^2 by grind]
  exact nn sq_nonneg (mul_nonneg (by grind) sq_nonneg)

private theorem psd₃ {a b c d e f : K} (ha : 0 < a) (hab : 0 < a*d-b^2)
    (hn : 0 < det₃ a b c d e f) (x y z : K) : 0 ≤ form₃ a b c d e f x y z := by
  have h : 0 < (a*d-b^2)*(a*f-c^2)-(a*e-b*c)^2 := by
    rw [show (a*d-b^2)*(a*f-c^2)-(a*e-b*c)^2 = a * det₃ a b c d e f by
      unfold det₃; grind]
    exact mul_pos ha hn
  apply unscale ha
  rw [show a * form₃ a b c d e f x y z = (a*x+b*y+c*z)^2 +
    ((a*d-b^2)*y^2 + 2*(a*e-b*c)*y*z + (a*f-c^2)*z^2) by
      unfold form₃; grind]
  exact nn sq_nonneg (psd₂ hab h y z)

private theorem psd₄ {a b c d e f g h i j : K} (ha : 0 < a) (hab : 0 < a*e-b^2)
    (ht : 0 < det₃ a b c e f h) (hu : 0 < det₄ a b c d e f g h i j)
    (x y z w : K) : 0 ≤ form₄ a b c d e f g h i j x y z w := by
  have h₁ : 0 < (a*e-b^2)*(a*h-c^2)-(a*f-b*c)^2 := by
    rw [show (a*e-b^2)*(a*h-c^2)-(a*f-b*c)^2 = a * det₃ a b c e f h by
      unfold det₃; grind]
    exact mul_pos ha ht
  have h₂ : 0 < det₃ (a*e-b^2) (a*f-b*c) (a*g-b*d) (a*h-c^2) (a*i-c*d) (a*j-d^2) := by
    rw [show det₃ (a*e-b^2) (a*f-b*c) (a*g-b*d) (a*h-c^2) (a*i-c*d) (a*j-d^2)
          = a*a * det₄ a b c d e f g h i j by unfold det₄ det₃; grind]
    exact mul_pos (mul_pos ha ha) hu
  apply unscale ha
  rw [show a * form₄ a b c d e f g h i j x y z w = (a*x+b*y+c*z+d*w)^2 +
     form₃ (a*e-b^2) (a*f-b*c) (a*g-b*d) (a*h-c^2) (a*i-c*d) (a*j-d^2) y z w by
      unfold form₄ form₃; grind]
  exact nn sq_nonneg (psd₃ hab h₁ h₂ y z w)

private theorem step {a x b : K} (ha : 0 < a) (hx : 0 ≤ x) (hb : 0 < b) :
    0 < a + x*b := sum_pos ha (mul_nonneg hx (by grind))

local macro "horner" : tactic =>
  `(tactic| (repeat' first
    | assumption
    | exact OrderedRing.sq_nonneg
    | apply OrderedRing.mul_nonneg
    | apply step
    | grind only))

private theorem root_lower (q : K) (h : 0 ≤ q) (hq : q^2=10) : 3 < q := by
  have h' : 0 < q+3 := by grind
  have eq : (q+3)*(q-3)=1 := by grind
  have : 0 < (q+3)*(q-3) := by rw [eq]; exact zero_lt_one
  rcases mul_pos_iff.mp this with l|l <;> grind

private theorem rad_pos (x s : K) (hs : 0 ≤ s) : 0 < rad x s := by
  unfold rad m
  exact sum_pos zero_lt_one (nn sq_nonneg hs)

private theorem even₁ (q x s : K) (hq : 3 < q) (hs : 0 ≤ s) :
    0 < e₁ q x s := by
  rw [show e₁ q x s =
     (10+8*q + s*(110+16*q + s*(190+8*q + s*90))) +
     x^2*(20+16*q + s*(560+16*q + s*180) + x^2*(370+8*q+s*90)) by
    unfold e₁ rad A W m
    grind only]
  horner

private theorem even₂ (q x s : K) (hq : 3 < q) (hq2 : q^2=10) (hs : 0 ≤ s) :
    0 < e₁ q x s * e₅ q x s - (e₂ q x s)^2 := by
  rw [show e₁ q x s * e₅ q x s - (e₂ q x s)^2 =
    (rad x s)^2 *
    (975+780*q + s*(10950+2280*q + s*(18975+2220*q + s*(9000+720*q))) +
      x^2*(1950+1560*q + s*(55950+5880*q+s*(18000+1440*q)) +
        x^2*(36975+3660*q+s*(9000+720*q)))) by
    unfold e₁ e₅ e₂ A B C W rad m
    grind only]
  apply mul_pos (sq_pos (show rad x s ≠ 0 from by have := rad_pos x s hs; grind))
  horner

private theorem odd_psd (q x s : K) (hq : 3 < q) (h₂ : q^2=10) (hs : 0 ≤ s)
    (H : Cubic K) : 0 ≤ oddForm q x s H := by
  apply psd₃
  · unfold C m
    have : 0 ≤ x^2 := sq_nonneg
    grind
  · rw [show C q x s * A q x s - (B q x s)^2 =
          975+780*q + m x s*(9000+720*q) by
          unfold A B C; grind only]
    have hm : 0 ≤ m x s := nn sq_nonneg hs
    horner
  · rw [show det₃ (C q x s) (B q x s) 0 (A q x s) (-90*x) (C q x s) =
          152100+58500*q +
          s*(714150+221400*q + s*(810000+64800*q)) +
          x^2*(228150+124200*q + s*(891000+129600*q) +
                x^2*(81000+64800*q)) by
          unfold det₃ A B C m; grind only]
    horner

private theorem even_psd (q x s : K) (hq : 3 < q) (h₂ : q^2=10) (hs : 0 ≤ s)
    (H : Cubic K) : 0 ≤ evenForm q x s H := by
  have h : 0 < (rad x s)^2 := sq_pos (by have := rad_pos x s hs; grind)
  apply psd₄ (even₁ q x s hq hs) (even₂ q x s hq h₂ hs)
  · unfold e₁ e₂ e₃ e₅ e₆ e₈
    rw [split₃, coeff₃ q x s h₂]
    apply mul_pos (sq_pos (by grind))
    horner
  · unfold e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀
    rw [split₄, coeff₄ q x s h₂]
    have cubed : 0 < ((rad x s)^2)^3 := by
      rw [show ∀ y : K, y^3=y*y*y by intro y; grind]
      exact mul_pos (mul_pos h h) h
    apply mul_pos cubed
    horner

private theorem scaled_nonneg (q x s : K) (hq : 3 < q) (h₂ : q^2=10)
    (hs : 0 ≤ s) (H : Cubic K) : 0 ≤ scaled (50+4*q) x s H := by
  rw [parity]
  exact mul_nonneg (by grind) (nn (even_psd q x s hq h₂ hs H)
    (mul_nonneg sq_nonneg (odd_psd q x s hq h₂ hs H)))

private theorem norm_nonneg (H : Cubic K) : 0 ≤ normSq H := by
  unfold normSq
  repeat' first
    | exact sq_nonneg
    | apply nn
    | apply mul_nonneg
    | grind only

private theorem root_upper (q : K) (h : 0 ≤ q) (hq : q^2=10) : 2*q < 7 := by
  apply Classical.byContradiction
  intro hn
  have hn' : 0 ≤ 2*q-7 := by grind
  have hp : 0 ≤ 2*q+7 := nn (mul_nonneg (by grind) h) (by grind)
  have hx := mul_nonneg hn' hp
  rw [show (2*q-7)*(2*q+7) = -9 by grind] at hx
  grind

/-- For a positive coefficient deficit, the negative term grows at
least as fast as the deficit times x⁶. The other terms cost at most
100000 x⁴ for x above one. -/
private theorem witness_negative (k q x : K) (hq : 0 ≤ q) (h₂ : q^2=10)
    (hk : 0 < 50+4*q-k) (hx : 1 < x) (hl : 100000 < (50+4*q-k)*x) :
    scaled k x 0 (witness q x) < 0 := by
  rw [witness_value k q x h₂]
  have hu := root_upper q hq h₂
  have hx' : 0 < x := by grind
  have hx₂ : x < x^2 := by
    have hz := mul_lt_mul_of_pos_left hx hx'
    rw [Semiring.mul_one, ← Semiring.pow_two] at hz
    exact hz
  have hx₄ : x^2 < x^4 := by
    have hz := mul_lt_mul_of_pos_left (show 1 < x^2 by grind) (show 0 < x^2 by grind)
    rw [Semiring.mul_one, show x^2*x^2=x^4 by grind] at hz
    exact hz
  have h₁ := mul_le_mul_of_nonneg_right (show 2536*q-3580 ≤ 10000 by grind)
    (show 0 ≤ x^4 by grind)
  have h₂' := mul_le_mul_of_nonneg_right (show 12280+14792*q ≤ 70000 by grind)
    (show 0 ≤ x^2 by grind)
  have h₃ : 5776*q-6820 ≤ 20000 := by grind
  have h₄ := mul_le_mul_of_nonneg_right (show 1 ≤ 1080-270*q by grind)
    (show 0 ≤ x^2 by grind)
  have h₅ : x^2 ≤ (1080-270*q)*x^2+(2144-434*q) := by grind
  have ht := mul_le_mul_of_nonneg_left h₅ (show 0 ≤ 50+4*q-k by grind)
  have hb := mul_lt_mul_of_pos_left hx₂ hk
  have hr : 100000 < (50+4*q-k)*((1080-270*q)*x^2+(2144-434*q)) := by grind
  have hc := mul_lt_mul_of_pos_right hr (show 0 < (1+x^2)^2 by
    apply sq_pos; grind)
  have hsq : (1+x^2)^2=1+2*x^2+x^4 := by grind
  rw [show (50+4*q-k)*((1080-270*q)*x^2+(2144-434*q))*(1+x^2)^2 =
     (50+4*q-k)*(1+x^2)^2*((1080-270*q)*x^2+(2144-434*q)) by grind] at hc
  grind

end Ring

/-! ## Admissible wall vectors and sharpness -/

section Field
variable {K : Type u} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

private theorem parametrization (t z : K) (h : t^2+z^2 ≤ 1) (hz : z ≠ 1) :
    ∃ x s : K, 0 ≤ s ∧ (1-z)*x=t ∧ (1-z)*m x s=1+z := by
  have nz : 1-z ≠ 0 := by grind
  let x := t * (1-z)⁻¹
  let s := (1+z) * (1-z)⁻¹ - x^2
  have ht : (1-z)*x=t := by
    unfold x
    rw [CommRing.mul_comm, Semiring.mul_assoc, Field.inv_mul_cancel nz, Semiring.mul_one]
  have hm : (1-z)*m x s=1+z := by
    unfold m s
    have := Field.inv_mul_cancel nz
    grind only
  refine ⟨x, s, ?_, ht, hm⟩
  apply unscale (sq_pos nz)
  have eq : (1-z)^2*s=1-z^2-t^2 := by unfold m at hm; grind only
  rw [eq]
  grind

/-- The sharp comparison, for every harmonic cubic in the wall frame. -/
theorem inequality (q : K) (hq : 0 ≤ q) (h₂ : q^2=10)
    (H : Cubic K) (t z : K) (h : t^2+z^2 ≤ 1) :
    0 ≤ gap (50+4*q) H t z := by
  by_cases hz : z=1
  · have ht : t=0 := by
      apply Classical.byContradiction
      intro hne
      rw [hz, show (1 : K)^2 = 1 by grind] at h
      have := sq_pos hne
      grind
    rw [hz, ht]
    unfold gap jump
    grind
  obtain ⟨x,s,hs,ht,hm⟩ := parametrization t z h hz
  apply unscale (show (0 : K) < 4 by grind)
  rw [change _ _ _ _ _ H ht hm]
  have hp : 0 ≤ (1-z)^4 := by
    rw [show (1-z)^4=((1-z)^2)^2 by grind]
    exact sq_nonneg
  exact mul_nonneg hp (scaled_nonneg q x s (root_lower q hq h₂) h₂ hs H)

/-- Arbitrarily large slopes are attained on the unit circle, so the
polynomial obstruction always corresponds to an admissible wall vector. -/
private theorem on_circle (x : K) : ∃ t z : K,
    t^2+z^2=1 ∧ z ≠ 1 ∧ (1-z)*x=t ∧ (1-z)*m x 0=1+z := by
  have hr : 0 < 1+x^2 := sum_pos zero_lt_one sq_nonneg
  let d := 2 * (1+x^2)⁻¹
  have hd : 0 < d := mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr hr)
  have hd' : d*(1+x^2)=2 := by
    unfold d
    rw [Semiring.mul_assoc, Field.inv_mul_cancel (by grind), Semiring.mul_one]
  refine ⟨d*x, 1-d, ?_, ?_, ?_, ?_⟩
  · grind only
  · grind
  · grind only
  · unfold m; grind only

theorem obstruction (q k : K) (hq : 0 ≤ q) (h₂ : q^2=10) (hk : k < 50+4*q) :
    ∃ (H : Cubic K) (t z : K), t^2+z^2=1 ∧ gap k H t z < 0 := by
  let r := 50+4*q-k
  have hr : 0 < r := by unfold r; grind
  let x := 1 + 100000*r⁻¹
  have hx : 1 < x := by
    have hy : 0 < 100000*r⁻¹ :=
      mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr hr)
    unfold x
    grind
  have hl : 100000 < r*x := by
    have he : r*x=r+100000 := by
      unfold x
      have := Field.mul_inv_cancel (show r ≠ 0 by grind)
      grind only
    rw [he]
    grind
  have ht := witness_negative k q x hq h₂ hr hx hl
  obtain ⟨t,z,hu,hz,ht',hm⟩ := on_circle x
  refine ⟨witness q x, t, z, hu, ?_⟩
  have hp : 0 < (1-z)^4 := by
    have hd : 0 < (1-z)^2 := sq_pos (by grind)
    rw [show (1-z)^4=((1-z)^2)^2 by grind]
    exact sq_pos (by grind)
  have hf := mul_neg_of_pos_of_neg hp ht
  rw [← change k t z x 0 _ ht' hm] at hf
  grind

/-- The wall inequality with coefficient 4 on the directional Gram term. -/
def Valid (c : K) : Prop :=
  ∀ (H : Cubic K) (t z : K), t^2+z^2 ≤ 1 →
    (jump H t z)^2 ≤ (1-z)*(4*(z*r₃₃ H+t*r₃₁ H)+c*(1-z)*normSq H)

/-- The coefficient c is valid exactly when c ≥ (50 + 4√10)/45.
The radical is specified by its sign and square in the given field. -/
theorem sharp (q c : K) (hq : 0 ≤ q) (h₂ : q^2=10) :
    Valid c ↔ 50+4*q ≤ 45*c := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    obtain ⟨H,t,z,hu,hf⟩ := obstruction q (45*c) hq h₂ (by grind)
    have := h H t z (by grind)
    unfold gap at hf
    grind
  · intro hc H t z h
    have h₁ := inequality q hq h₂ H t z h
    have h₃ := mul_nonneg (show 0 ≤ 45*c-(50+4*q) by grind)
      (mul_nonneg (show 0 ≤ (1-z)^2 from sq_nonneg) (norm_nonneg H))
    unfold gap at h₁
    grind


/-- The rational bound used in the flux estimate is strictly above
the threshold. -/
theorem rounded (q c : K) (hq : 0 ≤ q) (h₂ : q^2=10) (hc : 5*c=7) :
    50+4*q < 45*c ∧ Valid c := by
  have h₁ : 0 < 13 + 4*q := by grind
  have h₃ : 0 < (13+4*q)*(13-4*q) := by
    rw [show (13+4*q)*(13-4*q) = 9 by grind]
    grind
  have lt : 50+4*q < 45*c := by
    rcases mul_pos_iff.mp h₃ with h|h <;> grind
  exact ⟨lt, (sharp q c hq h₂).mpr (by grind)⟩

end Field
end Wall

#print axioms Wall.exhaustive
#print axioms Wall.coordinates
#print axioms Wall.inequality
#print axioms Wall.obstruction
#print axioms Wall.sharp
#print axioms Wall.rounded

