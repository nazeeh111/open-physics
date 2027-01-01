import DistanceProducts

/-!
# Two endpoint roots need two lifted sites

Exact end-to-end acceptance example. Each factor has a single real root.
Working with the explicit model also checks that the partition map and the
bound on the number of nonzero locations have the intended orientation.
-/

noncomputable section
namespace Lift
namespace Pair
open Set

abbrev Line := ↥(Icc (-1 : ℝ) 1)
abbrev Height := ↥(Icc (0 : ℝ) 1)

local instance heightOK : Fact ((0:ℝ) ≤ 1) := ⟨zero_le_one⟩
local instance lineNonempty : Nonempty Line := ⟨⟨0, by norm_num⟩⟩

/-- The two labels have real roots at opposite endpoints. -/
def pair : Model Line Height Bool :=
  Roots.problem (fun i : Bool => if i then 1 else -1) (fun _ => 0) id 1

def left (z : Line × Height) : ℝ := Real.sqrt (((z.1 : ℝ) + 1)^2 + (z.2 : ℝ)^2)
def right (z : Line × Height) : ℝ := Real.sqrt (((z.1 : ℝ) - 1)^2 + (z.2 : ℝ)^2)

theorem left_eq : pair.part false = left := by
  funext z
  simp [pair, Roots.problem, Roots.batch, Roots.radius, Finset.prod_filter,
    Fintype.prod_bool, left]

theorem right_eq : pair.part true = right := by
  funext z
  simp [pair, Roots.problem, Roots.batch, Roots.radius, Finset.prod_filter,
    Fintype.prod_bool, right]

theorem full_eq (z : Line × Height) : pair.full z = left z * right z := by
  have h : (∏ i, pair.part i z) = pair.full z :=
    Roots.partition (fun i : Bool => if i then 1 else -1) (fun _ => 0) id 1 z
  rw [← h, Fintype.prod_bool, left_eq, right_eq, mul_comm]

theorem cost_eq (u : Line → Height) :
    pair.cost u = peak left u * peak right u / peak pair.full u := by
  rw [Model.cost, Fintype.prod_bool, left_eq, right_eq, mul_comm]

theorem left_sq (z : Line × Height) :
    left z ^ 2 = ((z.1 : ℝ) + 1)^2 + (z.2 : ℝ)^2 :=
  Real.sq_sqrt (by positivity)

theorem right_sq (z : Line × Height) :
    right z ^ 2 = ((z.1 : ℝ) - 1)^2 + (z.2 : ℝ)^2 :=
  Real.sq_sqrt (by positivity)

theorem level_one (u : Line → Height) : 1 ≤ peak pair.full u := by
  let x : Line := ⟨0, by norm_num⟩
  have h : pair.full (x, ⊥) = 1 := by
    rw [full_eq]
    norm_num [left,right,x,Set.Icc.coe_bot]
  exact h.symm.trans_le ((pair.full_mono x (show (⊥ : Height) ≤ u x from bot_le)).trans
    (point_le_peak pair.cf pair.full_mono u x))

/-- The constant is the positive solution of C (C - 4) = 1. -/
def C : ℝ := 2 + Real.sqrt 5

theorem identities : C * (C - 4) = 1 ∧ 4 < C ∧ C < 5 := by
  unfold C
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hp := Real.sqrt_nonneg 5
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem row_bound {A B p : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : A^2 ≤ B^2 + 4) (hp : 1 ≤ p) (hm : A*B ≤ p) : A ≤ Real.sqrt (C*p) := by
  obtain ⟨hc, h4, _⟩ := identities
  apply Real.le_sqrt_of_sq_le
  by_contra! hx
  have hy : (C-4)*p < B^2 := by nlinarith
  have hp' : 0 < p := by linarith
  have hpos : 0 < (C-4)*p := mul_pos (by linarith) hp'
  have hh : (C*p)*((C-4)*p) < A^2*B^2 :=
    mul_lt_mul hx hy.le hpos (sq_nonneg _)
  have hq : (C*p)*((C-4)*p) = p^2 := by
    rw [show (C*p)*((C-4)*p) = C*(C-4)*p^2 by ring, hc, one_mul]
  rw [hq, ← mul_pow] at hh
  exact (not_lt_of_ge (pow_le_pow_left₀ (mul_nonneg ha hb) hm 2)) hh

theorem both_bounds (u : Line → Height) :
    peak left u ≤ Real.sqrt (C * peak pair.full u) ∧
    peak right u ≤ Real.sqrt (C * peak pair.full u) := by
  have h (x : Line) : left (x,u x) * right (x,u x) ≤ peak pair.full u :=
    (full_eq (x,u x)).symm.trans_le (point_le_peak pair.cf pair.full_mono u x)
  have l (z : Line × Height) : 0 ≤ left z := Real.sqrt_nonneg _
  have r (z : Line × Height) : 0 ≤ right z := Real.sqrt_nonneg _
  constructor
  · refine ciSup_le fun x => row_bound (l _) (r _) ?_
      (level_one u) (h x)
    rw [left_sq,right_sq]
    change ((x : ℝ) + 1)^2 + _ ≤ ((x : ℝ) - 1)^2 + _ + 4
    nlinarith [x.property.2]
  · refine ciSup_le fun x => row_bound (r _) (l _) ?_
      (level_one u) ((mul_comm _ _).trans_le (h x))
    rw [left_sq,right_sq]
    change ((x : ℝ) - 1)^2 + _ ≤ ((x : ℝ) + 1)^2 + _ + 4
    nlinarith [x.property.1]

theorem universal (u : Line → Height) : pair.cost u ≤ C := by
  obtain ⟨hL, hR⟩ := both_bounds u
  have nn : 0 ≤ peak right u := by rw [← right_eq]; exact pair.part_nonneg u true
  rw [cost_eq, div_le_iff₀ (pair.peak_pos u)]
  exact (mul_le_mul hL hR nn (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (mul_nonneg (by linarith [identities.2.1]) (pair.peak_pos u).le))


def minus : Line := ⟨-1, by norm_num⟩
def plus : Line := ⟨1, by norm_num⟩

def raised : Height := ⟨Real.sqrt (C - 4),
  Real.sqrt_nonneg _, by
    exact Real.sqrt_le_one.mpr (by linarith [identities.2.2])⟩

theorem raised_sq : (raised : ℝ)^2 = C - 4 :=
  Real.sq_sqrt (by linarith [identities.2.1])

def witness (x : Line) : Height := if x = minus ∨ x = plus then raised else ⊥

theorem base (x : Line) :
    left (x,⊥) = (x : ℝ) + 1 ∧ right (x,⊥) = 1 - (x : ℝ) := by
  have lo : -1 ≤ (x : ℝ) := x.property.1
  have hi : (x : ℝ) ≤ 1 := x.property.2
  change Real.sqrt (((x : ℝ) + 1)^2 + (0 : ℝ)^2) = _ ∧
    Real.sqrt (((x : ℝ) - 1)^2 + (0 : ℝ)^2) = _
  rw [zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, add_zero, Real.sqrt_sq (by linarith),
    show ((x : ℝ) - 1)^2 = (1 - (x : ℝ))^2 by ring,
    Real.sqrt_sq (by linarith)]
  exact ⟨rfl, rfl⟩

theorem full_witness : peak pair.full witness = 1 := by
  apply le_antisymm _ (level_one _)
  refine ciSup_le fun x => ?_
  rw [full_eq]
  by_cases hx : x = minus ∨ x = plus
  · rw [witness, if_pos hx]
    have h : (left (x,raised) * right (x,raised))^2 = 1 := by
      rw [mul_pow, left_sq, right_sq]
      change (((x : ℝ)+1)^2 + (raised:ℝ)^2) * (((x : ℝ)-1)^2 + (raised:ℝ)^2) = 1
      rw [raised_sq]
      rcases hx with rfl | rfl <;> norm_num [minus,plus] <;> nlinarith [identities.1]
    nlinarith
  · rw [witness, if_neg hx, (base x).1, (base x).2]
    nlinarith [sq_nonneg (x : ℝ)]

theorem achieved : pair.cost witness = C := by
  have hL : Real.sqrt C ≤ peak left witness := by
    have v : left (plus,witness plus) = Real.sqrt C := by
      rw [witness, if_pos (Or.inr rfl)]
      change Real.sqrt (((1:ℝ)+1)^2 + (raised:ℝ)^2) = Real.sqrt C
      rw [raised_sq, show ((1:ℝ)+1)^2 + (C-4) = C by ring]
    apply v.symm.trans_le
    rw [← left_eq]
    exact point_le_peak (pair.cg false) (pair.mg false) witness plus
  have hR : Real.sqrt C ≤ peak right witness := by
    have v : right (minus,witness minus) = Real.sqrt C := by
      rw [witness, if_pos (Or.inl rfl)]
      change Real.sqrt (((-1:ℝ)-1)^2 + (raised:ℝ)^2) = Real.sqrt C
      rw [raised_sq, show ((-1:ℝ)-1)^2 + (C-4) = C by ring]
    apply v.symm.trans_le
    rw [← right_eq]
    exact point_le_peak (pair.cg true) (pair.mg true) witness minus
  apply le_antisymm (universal _)
  rw [cost_eq, full_witness, div_one]
  exact (Real.mul_self_sqrt (show 0 ≤ C by linarith [identities.2.1])).symm.trans_le
    (mul_le_mul hL hR (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hL))

theorem exact_sup : (⨆ u, pair.cost u) = C := by
  have h : IsGreatest (range pair.cost) C := by
    refine ⟨⟨witness, achieved⟩, ?_⟩
    rintro _ ⟨u,rfl⟩
    exact universal u
  exact h.csSup_eq

/-- If only one point is raised, one of the two row suprema stays at most two. -/
theorem short_row {u : Line → Height} (x : Line) (h : ∀ y, y ≠ x → u y = ⊥) :
    peak left u ≤ 2 ∨ peak right u ≤ 2 := by
  have lo : -1 ≤ (x:ℝ) := x.property.1
  have hi : (x:ℝ) ≤ 1 := x.property.2
  have hy : (u x : ℝ)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (u x).property.1 (u x).property.2 2
  have hh : left (x,u x) ≤ 2 ∨ right (x,u x) ≤ 2 := by
    rcases le_total (x:ℝ) 0 with hx | hx
    · left
      have q := left_sq (x,u x)
      change left (x,u x)^2 = ((x:ℝ)+1)^2 + (u x:ℝ)^2 at q
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hx (show 0 ≤ (x:ℝ)+2 by linarith)]
    · right
      have q := right_sq (x,u x)
      change right (x,u x)^2 = ((x:ℝ)-1)^2 + (u x:ℝ)^2 at q
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hx (show (x:ℝ)-2 ≤ 0 by linarith)]
  rcases hh with hx | hx
  · left
    refine ciSup_le fun y => ?_
    by_cases he : y=x
    · exact he.symm ▸ hx
    · rw [h y he, (base y).1]
      linarith [y.property.2]
  · right
    refine ciSup_le fun y => ?_
    by_cases he : y=x
    · exact he.symm ▸ hx
    · rw [h y he, (base y).2]
      linarith [y.property.1]

theorem one_site_lt {u : Line → Height} (x : Line) (h : ∀ y, y ≠ x → u y = ⊥) :
    pair.cost u < C := by
  have hp := level_one u
  have hgt : 4 < C * peak pair.full u :=
    identities.2.1.trans_le (le_mul_of_one_le_right (by linarith [identities.2.1]) hp)
  have ht : 2 < Real.sqrt (C * peak pair.full u) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
    exact hgt
  have hL : 0 ≤ peak left u := by rw [← left_eq]; exact pair.part_nonneg u false
  have hR : 0 ≤ peak right u := by rw [← right_eq]; exact pair.part_nonneg u true
  obtain ⟨a,b⟩ := both_bounds u
  rw [cost_eq, div_lt_iff₀ (pair.peak_pos u)]
  have hc : 0 ≤ C * peak pair.full u := by linarith
  apply lt_of_lt_of_eq _ (Real.mul_self_sqrt hc)
  rcases short_row x h with hx | hx
  · exact (mul_le_mul hx b hR (by norm_num)).trans_lt
      (mul_lt_mul_of_pos_right ht (by linarith))
  · rw [mul_comm (peak left u)]
    exact (mul_le_mul hx a hL (by norm_num)).trans_lt
      (mul_lt_mul_of_pos_right ht (by linarith))

end Pair
end Lift
