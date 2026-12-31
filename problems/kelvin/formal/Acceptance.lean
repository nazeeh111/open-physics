import Foam
open Foam
variable {I E R : Type} [Fintype I] [Fintype E] [DecidableEq I]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]

example (a b : E → I) (f : E → R) : ∑ i, transfer a b f i = 0 :=
  cancels a b f

example (a b : E → I) (t : E → R) (P V p r D : I → R) (h : R)
    (fixvol : ∀ i, V i = 0) (stationary : ∑ i, r i = 0)
    (localBound : ∀ i, h * D i ≤ P i - p i * V i + (V i)^2/2 - r i + transfer a b t i) :
    h * ∑ i, D i ≤ ∑ i, P i :=
  gluing a b t P V p r D h fixvol stationary localBound

example (a b : E → I) (t : E → R) (P V p r D : I → R) (h : R) (h0 : 0 < h)
    (fixvol : ∀ i, V i = 0) (stationary : ∑ i, r i = 0)
    (localBound : ∀ i, h * D i ≤ P i - p i * V i + (V i)^2/2 - r i + transfer a b t i)
    (nn : ∀ i, 0 ≤ D i) (zero : ∑ i, P i = 0) : ∀ i, D i = 0 :=
  rigid a b t P V p r D h h0 fixvol stationary localBound nn zero

example (a s m b d e : R) (pos : 0 < m) (nn : 0 ≤ s) (lower : m ≤ a)
    (err : e = s^2 - 2*a*b + a^2*d) (epos : 0 ≤ e) :
    b + a*(1-d)/2 - (s^2-a^2)^2/(2*m^3) ≤ s ∧ s ≤ b + a*(1-d)/2 + e/(2*m) :=
  envelope s a b d e m nn pos lower epos err

example (p x c d b : R) (hp : 0 < p) (h : b ≤ d - c^2/p) :
    b ≤ p*x^2 + 2*x*c + d := pivot p x c d b hp h

example (B L U v eps seam : R) (lo : L ≤ B) (hi : B ≤ U)
    (floor : B ≤ v) (repair : v ≤ B + seam) (gap : U - L + seam < eps) :
    L ≤ v ∧ v ≤ U + seam ∧ U + seam - L < eps :=
  squeeze lo hi floor repair gap

-- A changed sign on the second incidence fails even on one loop.
example : ¬ (∀ t : R, t + t = 0) := by
  intro h
  have h1 := h 1
  linarith

#print axioms Foam.cancels
#print axioms Foam.gluing
#print axioms Foam.rigid
#print axioms Foam.envelope
#print axioms Foam.pivot
#print axioms Foam.squeeze

example (x y : R) (m n : ℕ) (hm : 0 < (m : R)) (hn : 0 < (n : R)) :
    composeH (repeatH (-2,1,x) m) (repeatH (-1,-1,y) n) ≠
    composeH (repeatH (-1,-1,y) n) (repeatH (-2,1,x) m) :=
  obstruction x y m n hm hn

example (g : Equiv.Perm E) (cost pot count : E → R) (a : R)
    (h : ∀ i, a*count i ≤ cost i + pot i - pot (g i)) :
    a * ∑ i, count i ≤ ∑ i, cost i := cycle_bound g cost pot count a h

#print axioms Foam.repeatH_eq
#print axioms Foam.obstruction
#print axioms Foam.cycle_bound

example (a b c x y z : R) (h : a+b+c=0) (k : x+y+z=0) :
    3 * ((a^2+x^2)-(b^2+y^2))^2 ≤ (a^2+b^2+c^2+x^2+y^2+z^2)^2 :=
  robin_vertex a b c x y z h k
example (r u y : R) (h : r^2 ≤ (16/1000:R)^2) :
    (4/1000:R)*(u^2+y^2) ≤
      (45/1000-34*r^2)*u^2 + (1-25*r^2)*y^2 - (201/10)*r*u*y :=
  long_wave_margin r u y h
#print axioms Foam.robin_vertex
#print axioms Foam.long_wave_margin
#print axioms Foam.average_pairing
#print axioms Foam.average_gain
