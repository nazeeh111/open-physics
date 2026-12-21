import Q733.Proximity

/-! Integer classification, the short checks and the comparison of the
rational energy bounds. The inequalities for the energy of a sector
and the global certificate are hypotheses, evaluated separately. -/

namespace Q733.Proximity
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 4000

theorem patterns (t x y z r : ℕ) (size : t+x+y+z+r = 7)
    (xy : x ≤ y) (yz : y ≤ z) (even : r%2 = 0) (weight : 5 ≤ r+x+y) :
    (t=0 ∧ x=1 ∧ y=2 ∧ z=2 ∧ r=2) ∨
    (t=0 ∧ x=0 ∧ y=1 ∧ z=2 ∧ r=4) ∨
    (t=0 ∧ x=1 ∧ y=1 ∧ z=1 ∧ r=4) ∨
    (t=0 ∧ x=0 ∧ y=0 ∧ z=1 ∧ r=6) ∨
    (t=1 ∧ x=0 ∧ y=1 ∧ z=1 ∧ r=4) ∨
    (t=1 ∧ x=0 ∧ y=0 ∧ z=0 ∧ r=6) := by
  have hr : r = 2 ∨ r = 4 ∨ r = 6 := by omega
  rcases hr with h | h | h
  · left
    omega
  · have ht : t = 0 ∨ t = 1 := by omega
    rcases ht with ht | ht
    · have hx : x = 0 ∨ x = 1 := by omega
      rcases hx with hx | hx
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · have ht : t = 0 ∨ t = 1 := by omega
    rcases ht with ht | ht
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))

theorem parity_tradeoff (δ ε a b : ℝ) (pos : 0 ≤ a) (leak : 0 ≤ δ) (err : 0 ≤ ε)
    (energy : (1-δ)*a ≤ ε + δ*b)
    (lower : 1172/1000000 ≤ a^2) (upper : b^2 ≤ 699/1000) :
    1 < 26*δ+30*ε :=
  square_tradeoff 26 30 δ ε a b (1172/1000000) (699/1000)
    (by norm_num) (by norm_num) pos leak err energy lower upper (by norm_num) (by norm_num)

theorem pair_tradeoff (δ ε a b : ℝ) (pos : 0 ≤ a) (leak : 0 ≤ δ) (err : 0 ≤ ε)
    (energy : (1-δ)*a ≤ ε + δ*b)
    (table : (169/1000000 ≤ a^2 ∧ b^2 ≤ 614/1000) ∨
      (2030/1000000 ≤ a^2 ∧ b^2 ≤ 818/1000) ∨
      (567/1000000 ≤ a^2 ∧ b^2 ≤ 601/1000) ∨
      (177/1000000 ≤ a^2 ∧ b^2 ≤ 632/1000) ∨
      (1/32 ≤ a^2 ∧ b^2 ≤ 2)) :
    1 < 62*δ+77*ε := by
  rcases table with h | h | h | h | h
  all_goals
    exact square_tradeoff 62 77 δ ε a b _ _ (by norm_num) (by norm_num)
      pos leak err energy h.1 h.2 (by norm_num) (by norm_num)

/-- A quadratic bound on a Pauli mean gives a straight-line tradeoff.
Here t is the error times its proposed coefficient. -/
theorem short_line (r δ t m a k B H : ℝ)
    (miss : 1-r ≤ 2*δ) (leak : 0 ≤ δ) (err : 0 ≤ t)
    (ma : 0 < m) (small : 0 ≤ a) (big : a ≤ 1) (rel : m*(1-a) = 2)
    (pos : 0 < k) (bound : k*r^2 ≤ B + H*t^2)
    (first : B < k*a^2) (last : B+H < k) :
    1 < m*δ+t := by
  by_contra! h
  have ht : t ≤ 1 := by linarith only [h, mul_nonneg ma.le leak]
  have low : a+(1-a)*t ≤ r := by
    apply le_of_mul_le_mul_left _ ma
    linarith only [h, rel, congrArg (fun z : ℝ => z*t) rel, mul_le_mul_of_nonneg_left miss ma.le]
  have p := add_nonneg small (mul_nonneg (sub_nonneg.mpr big) err)
  have q := mul_le_mul_of_nonneg_left (mul_le_mul low low p (p.trans low)) pos.le
  have side := mul_nonneg (mul_nonneg (mul_nonneg pos.le small) (sub_nonneg.mpr big))
    (mul_nonneg err (sub_nonneg.mpr ht))
  rcases ht.eq_or_lt with e | lt
  · rw [e] at q bound
    linarith only [q, bound, last]
  · have f : 0 < 1-t^2 := by
      linarith only [mul_lt_mul_of_pos_left lt (show (0:ℝ) < 1 by norm_num),
        mul_le_mul_of_nonneg_left ht err]
    linarith only [q, side, bound, mul_lt_mul_of_pos_right first f,
      mul_le_mul_of_nonneg_right last.le (sq_nonneg t)]

theorem one_tradeoff (r δ ε : ℝ)
    (miss : 1-r ≤ 2*δ) (leak : 0 ≤ δ) (err : 0 ≤ ε)
    (bound : 5*r^2 ≤ 1+462*ε^2) :
    1 < 4*δ+11*ε := by
  exact short_line r δ (11*ε) 4 (1/2) 5 1 (462/121) miss leak
    (mul_nonneg (by norm_num) err) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith only [bound]) (by norm_num) (by norm_num)

theorem two_tradeoff (r δ ε c : ℝ)
    (miss : 1-r ≤ 2*δ) (leak : 0 ≤ δ) (err : 0 ≤ ε)
    (lo : 167/1000000 ≤ c) (hi : c ≤ 168/1000000)
    (bound : 215/1000000+c*(10*r^2-9) ≤ ε^2) :
    1 < 17*δ+52*ε := by
  exact short_line r δ (52*ε) 17 (15/17) (10*c) (9*c-215/1000000) (1/2704)
    miss leak (mul_nonneg (by norm_num) err) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by linarith only [lo]) (by linarith only [bound])
    (by linarith only [hi]) (by linarith only [lo])

theorem three_tradeoff (r δ ε : ℝ)
    (miss : 1-r ≤ 2*δ) (leak : 0 ≤ δ) (err : 0 ≤ ε)
    (bound : 3*r^2 ≤ 1+462*ε^2) :
    1 < 5*δ+16*ε := by
  exact short_line r δ (16*ε) 5 (3/5) 3 1 (462/256) miss leak
    (mul_nonneg (by norm_num) err) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith only [bound]) (by norm_num) (by norm_num)

theorem local_tradeoff (δ ε : ℝ) (leak : 0 ≤ δ) (err : 0 ≤ ε)
    (cases : 1 < 4*δ+11*ε ∨ 1 < 17*δ+52*ε ∨ 1 < 5*δ+16*ε ∨ 1 < 26*δ+30*ε) :
    1 < 26*δ+52*ε := by
  rcases cases with h | h | h | h <;> linarith only [leak,err,h]

theorem consequences (p ε : ℝ) (trade : 1 < 62*(1-p) + 77*ε) :
    (ε = 0 → p < 61/62) ∧ (p = 1 → 1/77 < ε) := by
  constructor <;> intro h <;> linarith only [h,trade]

end
end Q733.Proximity
