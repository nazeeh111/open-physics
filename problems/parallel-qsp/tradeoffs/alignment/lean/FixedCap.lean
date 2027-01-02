import Packet

/-!
# The first-packet estimate for Cartesian roots

The normalization is by the larger of the two endpoint distances.
All lists are finite and contain one index per occurrence. Products
are evaluated on the real interval from zero to one.
-/

noncomputable section
open Finset Real
namespace Alignment
namespace Vanish

def sq (a b x : ℝ) : ℝ := (x-a)^2+b^2

def base (a b : ℝ) : ℝ := max (sq a b 0) (sq a b 1)

def normTerm (a b x : ℝ) : ℝ := √(sq a b x/base a b)

theorem base_lower (a b : ℝ) : 1/4 ≤ base a b := by
  have v := le_max_left (sq a b 0) (sq a b 1)
  have w := le_max_right (sq a b 0) (sq a b 1)
  unfold base sq at *
  linarith only [v,w,sq_nonneg (a-1/2),sq_nonneg b]

theorem base_pos (a b : ℝ) : 0 < base a b :=
  lt_of_lt_of_le (by norm_num) (base_lower a b)

theorem normalized_sq (a b x : ℝ) : normTerm a b x ^ 2 = sq a b x / base a b :=
  sq_sqrt (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (base_pos a b).le)

theorem normalized_id (a b x : ℝ) :
    shape (1-sq a b 0/base a b) (1-sq a b 1/base a b) (1/base a b) x =
      1-normTerm a b x^2 := by
  rw [normalized_sq,shape]
  have h := base_pos a b
  field_simp
  unfold sq
  ring

theorem left_nonneg (a b : ℝ) : 0 ≤ 1-sq a b 0/base a b :=
  sub_nonneg.mpr ((div_le_one (base_pos a b)).mpr (le_max_left _ _))

theorem right_nonneg (a b : ℝ) : 0 ≤ 1-sq a b 1/base a b :=
  sub_nonneg.mpr ((div_le_one (base_pos a b)).mpr (le_max_right _ _))

theorem normalized_range (a b x : ℝ) (hx : 0 ≤ x) (hy : x ≤ 1) :
    0 ≤ normTerm a b x ∧ normTerm a b x ≤ 1 := by
  have h := shape_nonneg (left_nonneg a b) (right_nonneg a b)
    (one_div_nonneg.mpr (base_pos a b).le) hx hy
  rw [normalized_id] at h
  refine ⟨sqrt_nonneg _,?_⟩
  exact le_of_sq_le_sq (by linarith only [h]) zero_le_one

theorem projection (a b x : ℝ) :
    |x-a| ≤ 2*base a b*normTerm a b x := by
  have h := base_pos a b
  have v0 : 0 ≤ normTerm a b x := sqrt_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (by norm_num) h.le) v0)
  rw [sq_abs,mul_pow,normalized_sq]
  have v : (2*base a b)^2*(sq a b x/base a b) = 4*base a b*sq a b x := by
    field_simp
    ring
  rw [v]
  have w : (x-a)^2 ≤ sq a b x := le_add_of_nonneg_right (sq_nonneg _)
  refine w.trans (le_mul_of_one_le_left ((sq_nonneg _).trans w) ?_)
  linarith only [base_lower a b]

theorem normalized_lipschitz (a b x y : ℝ) :
    normTerm a b x - normTerm a b y ≤ 2*|x-y| := by
  have pos : 0 ≤ normTerm a b x := sqrt_nonneg _
  have pos' : 0 ≤ normTerm a b y := sqrt_nonneg _
  rcases lt_or_ge 0 (normTerm a b x + normTerm a b y) with s|s
  · have B := base_pos a b
    have v : |x-a+(y-a)| ≤ 2*base a b*(normTerm a b x + normTerm a b y) := by
      rw [mul_add]
      exact (abs_add_le _ _).trans (add_le_add (projection a b x) (projection a b y))
    have e : sq a b x - sq a b y = (x-y)*(x-a+(y-a)) := by unfold sq; ring
    have h : sq a b x - sq a b y ≤ |x-y| * (2*base a b*(normTerm a b x+normTerm a b y)) := by
      rw [e]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left v (abs_nonneg _)
    have w : ∀ z, base a b * normTerm a b z^2 = sq a b z := by
      intro z
      rw [normalized_sq,mul_div_cancel₀ _ B.ne']
    apply le_of_mul_le_mul_left _ (mul_pos B s)
    linarith only [h,w x,w y]
  · linarith only [pos,pos',s,abs_nonneg (x-y)]

variable {k q : ℕ} {L A : ℝ}

theorem promised_size (hk : 2 ≤ k) (hL : 0 ≤ L) (h : L ≤ A) :
    ∃ B : ℕ, L ≤ k*(B*log (4/3)) ∧ 8*(B:ℝ)+169 ≤ 177*(1+A/k) := by
  have p : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have a := (div_nonneg (hL.trans h) p.le)
  let B := ⌈4*(A/k)⌉₊
  have low : 4*(A/k) ≤ B := Nat.le_ceil _
  have high : (B:ℝ) < 4*(A/k)+1 := Nat.ceil_lt_add_one (mul_nonneg (by norm_num) a)
  have z := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/4)
  have b : 1/4 ≤ log (4/3) := by
    rw [show (4/3:ℝ) = (3/4)⁻¹ by norm_num,log_inv]
    linarith only [z]
  refine ⟨B,?_,by linarith only [high,a]⟩
  have v := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg B)
  have u : A/k ≤ B*log (4/3) := by linarith only [v,low]
  exact h.trans (by rw [mul_comm]; exact (div_le_iff₀ p).mp u)

theorem exponent_transfer (hk : 2 ≤ k) (hq : 0 < q) (hL : 0 ≤ L) (h : L ≤ A)
    {B : ℕ} (hb : 8*(B:ℝ)+169 ≤ 177*(1+A/k)) :
    -((1/(k:ℝ)-(8*B+169)/(k*q))*L)+L ≤
      (1-1/(k:ℝ))*A + 177*(1+A/k)*A/(k*q) := by
  have p : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have z : 0 < (k:ℝ) := lt_of_lt_of_le zero_lt_one p
  have q0 : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have n := sub_nonneg.mpr ((div_le_one z).mpr p)
  have v := mul_le_mul_of_nonneg_left h n
  have w := mul_le_mul hb h hL
    ((show (0:ℝ) ≤ 8*B+169 by positivity).trans hb)
  have t := div_le_div_of_nonneg_right w (mul_pos z q0).le
  have e : (8*(B:ℝ)+169)*L/(k*q) = ((8*B+169)/(k*q))*L := by ring
  rw [e] at t
  linarith only [v,t]

/-- The full input product is assumed to be at most exp(-L).
After selecting exactly q roots the protected packet costs at most the
first-order target plus 177 times the displayed correction. -/
theorem cartesian_packet {I : Finset ℕ} (a b : ℕ → ℝ)
    (hk : 2 ≤ k) (hq : 0 < q) (lo : k*q ≤ I.card) (hi : I.card < k*(q+1))
    (hL : 0 ≤ L) (h : L ≤ A)
    (whole : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      ∏ i ∈ I, normTerm (a i) (b i) x ≤ exp (-L)) :
    ∃ S ⊆ I, S.card = q ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      (∏ i ∈ S, normTerm (a i) (b i) x) * exp L ≤
      exp ((1-1/(k:ℝ))*A + 177*(1+A/k)*A/(k*q)) := by
  obtain ⟨B,hb,cb⟩ := promised_size hk hL h
  obtain ⟨S,sub,size,u⟩ := one_packet
    (fun i => normTerm (a i) (b i))
    (fun i => 1-sq (a i) (b i) 0/base (a i) (b i))
    (fun i => 1-sq (a i) (b i) 1/base (a i) (b i))
    (fun i => 1/base (a i) (b i))
    (fun _ _ => left_nonneg _ _) (fun _ _ => right_nonneg _ _)
    (fun _ _ => one_div_nonneg.mpr (base_pos _ _).le)
    (fun _ _ x => normalized_range _ _ x)
    (fun _ _ x y => normalized_lipschitz _ _ x y)
    (fun _ _ x _ _ => normalized_id _ _ x)
    hk hq lo hi hL hb whole
  refine ⟨S,sub,size,?_⟩
  intro x hx hy
  refine (mul_le_mul_of_nonneg_right (u x hx hy) (exp_pos L).le).trans ?_
  rw [← exp_add,exp_le_exp]
  exact exponent_transfer hk hq hL h cb

end Vanish
end Alignment
