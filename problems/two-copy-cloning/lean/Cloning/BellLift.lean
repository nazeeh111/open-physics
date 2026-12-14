/-! Integer component identities for the two-qubit Bell lift in
Polynomial matrix bounds for two-copy quantum cloning. The scaled
Bell kets have entries in {-1,0,1}. The factor sqrt 2, orthogonality
of different output labels and the logical gates are handled in the paper. -/
namespace Cloning.BellLift

abbrev G := Fin 4
abbrev Bit := Fin 2

def p (i : G) (a b : Bit) : Int :=
  if i.val = 0 then if a = b then 1 else 0
  else if i.val = 1 then if a = b then 0 else 1
  else if i.val = 2 then if a = b then 0 else if a.val = 0 then -1 else 1
  else if a = b then if a.val = 0 then 1 else -1 else 0

def r (i : G) : Int := if i.val = 2 then -1 else 1

def χ (i j : G) : Int :=
  if i.val = 0 ∨ j.val = 0 ∨ i = j then 1 else -1

def sign (b : Bool) : Int := if b then 1 else -1

/-- Entry of p_i transpose times p_j, also the scaled Bell ket. -/
def c (i j : G) (a b : Bit) : Int :=
  p i 0 a * p j 0 b + p i 1 a * p j 1 b

def dot (i j k l : G) : Int :=
  c i j 0 0 * c k l 0 0 + c i j 0 1 * c k l 0 1 +
  c i j 1 0 * c k l 1 0 + c i j 1 1 * c k l 1 1

/-- Sign of the output swap on the ket indexed by i,k. -/
def swapSign (i k : G) : Int := r i * r k * χ i k

def alpha (i k : G) (t : Bool) : Int := sign t * r i * χ i k

def m4 (i j k l : G) (t u : Bool) : Int :=
  alpha j l u + swapSign i j * alpha i k t

def positive (k l : G) (t u : Bool) : Bool :=
  sign t * sign u * χ k l == 1

set_option maxHeartbeats 5000000 in
theorem transpose :
    ∀ (i k : G) (a b : Bit), c i k b a = swapSign i k * c i k a b := by
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem contractions :
    ∀ (i j k l : G),
       dot i j i k = (if j = k then 2 else 0) ∧
       dot i j j l = (if i = l then 2 * swapSign i j else 0) := by
  decide +kernel

set_option maxHeartbeats 10000000 in
/-- The square of four times the mixed coefficient is twice one plus
the signed payoff. The Bell matrix has squared norm two. -/
theorem mixedWeight :
    ∀ (i j k l : G) (t u : Bool),
      m4 i j k l t u * m4 i j k l t u =
      2 * (1 + sign t * χ i k * χ i j * sign u * χ j l) := by
  decide +kernel

set_option maxHeartbeats 10000000 in
/-- After the contractions, only a positive sector contributes.
The second equation includes the transpose of the last Bell ket. -/
theorem endpointSigns :
    ∀ (i j k l : G) (t u : Bool),
      m4 i k k l t u = (if positive k l t u then 2 * alpha k l u else 0) ∧
      swapSign l j * m4 l j k l t u * swapSign k l =
        (if positive k l t u then 2 * alpha k l u else 0) := by
  decide +kernel

end Cloning.BellLift
