import CQC.SmallMixed

/-! Pointwise lower bound for the scalar kernel on the first
quadrant of the disk. The evenness reduction is made after averaging. -/
noncomputable section
namespace CQC.Small.Kernel
open Set

def pair (s u v : ℝ) := value s (v^2) u

def rhs (s x z u v : ℝ) :=
  pair s x z + slope s (z^2) x*(u-x) + slope s (x^2) z*(v-z) +
  remainder s 0 x u + remainder s 0 z v + mixed s x z*min 0 ((u-x)*(v-z))

theorem pair_swap (s u v : ℝ) : pair s u v = pair s v u := by
  unfold pair value
  rw [add_comm (v^2)]

theorem rhs_swap (s x z u v : ℝ) : rhs s x z u v = rhs s z x v u := by
  unfold rhs mixed
  rw [pair_swap s x z,add_comm (x^2) (z^2),mul_comm (u-x) (v-z)]
  ring

variable {s x z u v : ℝ}

theorem lower_ordered (hs : s ∈ Icc (0:ℝ) 1) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : x^2+z^2 < 1) (he : u^2+v^2 < 1)
    (hp : x ≤ u ∨ v ≤ z) :
    rhs s x z u v ≤ pair s u v := by
  have hm : x^2+v^2 < 1 := by
    rcases hp with h|h
    · exact (add_le_add (pow_le_pow_left₀ hx h 2) le_rfl).trans_lt he
    exact (add_le_add le_rfl (pow_le_pow_left₀ hv h 2)).trans_lt hd
  have hm' : v^2+x^2 < 1 := by rwa [add_comm]
  have he' : v^2+u^2 < 1 := by rwa [add_comm]
  have a := expand hs (sq_nonneg _) hd hm
  have b := expand hs (sq_nonneg _) hm' he'
  have c := remainder_ge hs (sq_nonneg _) hz hv hd hm
  have d := remainder_ge hs (sq_nonneg _) hx hu hm' he'
  have e := slope_cross hs hx hz hv hd hm hp
  change pair s v x = pair s z x + _ + _ at a
  rw [pair_swap s v x,pair_swap s z x] at a
  unfold rhs
  unfold pair at a ⊢
  linarith only [a,b,c,d,e]

theorem lower (hs : s ∈ Icc (0:ℝ) 1) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : x^2+z^2 < 1) (he : u^2+v^2 < 1) :
    rhs s x z u v ≤ pair s u v := by
  rcases le_total x u with h|h
  · exact lower_ordered hs hx hz hu hv hd he (Or.inl h)
  rw [pair_swap s u v,rhs_swap]
  rw [add_comm] at hd he
  exact lower_ordered hs hz hx hv hu hd he (Or.inr h)

def net (s u v : ℝ) := pair s u v - 17/20*value s 0 v
def slopeV (s x z : ℝ) := slope s (x^2) z - 17/20*slope s 0 z

theorem difference (hs : s ∈ Icc (0:ℝ) 1) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : x^2+z^2 < 1) (he : u^2+v^2 < 1) :
    net s x z + slope s (z^2) x*(u-x) + slopeV s x z*(v-z) +
      s*value s 0 u*(u-x)^2 + (3/20)*s*(v-z)^2 +
      mixed s x z*min 0 ((u-x)*(v-z)) ≤ net s u v := by
  have hx1 : x^2 < 1 := by linarith only [hd,sq_nonneg z]
  have hz1 : z^2 < 1 := by linarith only [hd,sq_nonneg x]
  have hu1 : u^2 < 1 := by linarith only [he,sq_nonneg v]
  have hv1 : v^2 < 1 := by linarith only [he,sq_nonneg u]
  have a := lower hs hx hz hu hv hd he
  have b := expand hs (b := 0) le_rfl (by simpa using hz1 : 0+z^2 < 1)
    (by simpa using hv1 : 0+v^2 < 1)
  have c := pure_ge hs hx hu hx1 hu1
  have d := pure_ge hs hz hv hz1 hv1
  have e := le_mul_of_one_le_right (mul_nonneg hs.1 (sq_nonneg (v-z)))
    (major hs (b := 0) le_rfl (by simpa using hv1 : 0+v^2 < 1))
  unfold net slopeV
  unfold rhs at a
  linarith only [a,b,c,d,e]

end CQC.Small.Kernel
