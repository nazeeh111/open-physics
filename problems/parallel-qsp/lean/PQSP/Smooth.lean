import PQSP.Grid
import PQSP.Features

/-! A geometric-series estimate by induction down four children per cell. -/
noncomputable section
namespace PQSP

open Finset

variable {ι : Type*} {s : Finset ι} {x f g : ι → ℝ}

theorem disc_add (s : Finset ι) (x f g : ι → ℝ) :
    Disc s x (fun i => f i + g i) = Disc s x f + Disc s x g := by
  simp only [Disc, mul_add, sum_add_distrib]

theorem disc_sub (s : Finset ι) (x f g : ι → ℝ) :
    Disc s x (fun i => f i - g i) = Disc s x f - Disc s x g := by
  simp only [Disc, mul_sub, sum_sub_distrib]

theorem disc_congr (h : ∀ i ∈ s, f i = g i) : Disc s x f = Disc s x g :=
  sum_congr rfl fun i hi => by rw [h i hi]

theorem disc_split (s : Finset ι) (x f g : ι → ℝ) :
    |Disc s x f| ≤ |Disc s x (fun i => f i - g i)| + |Disc s x g| := by
  rw [disc_sub]
  exact (by simpa using abs_add_le (Disc s x f - Disc s x g) (Disc s x g))

variable [Fintype ι] {w : ι → ℂ} {L : ℕ} {z : ℂ} {l : ℕ} {t : Key} {u : ℝ}

abbrev square (w : ι → ℂ) (l : ℕ) (t : Key) := cell (grid w l) t

theorem sum_four {f : ι → ℝ} {b : ℝ} (hp : 0 ≤ b)
    (h : ∀ v ∈ kids w l t, |Disc (square w (l+1) v) x f| ≤ b) :
    |Disc (square w l t) x f| ≤ 4*b := by
  unfold Disc square
  rw [child_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum h).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hh : ((kids w l t).card : ℝ) ≤ 4 := by exact_mod_cast kids_count w l t
  exact mul_le_mul_of_nonneg_right hh hp

def potential (w : ι → ℂ) (z : ℂ) (a : ℝ) (i : ι) : ℝ := Real.log ‖z-w i‖ - a

def Separate (w : ι → ℂ) (z : ℂ) (l : ℕ) (t : Key) (u : ℝ) : Prop :=
  ∀ i ∈ square w l t, rad l ≤ u * ‖z-w i‖

theorem local_approx (hsep : Separate w z l t u) (a : ℝ)
    (hu : 0 < u) (hb : u ≤ 1/2) :
    ∃ P, Fits (features w) P ∧
      ∀ i ∈ square w l t, |potential w z a i - P i| ≤ 2*u^3 := by
  classical
  by_cases ne : (square w l t).Nonempty
  · obtain ⟨j,hj⟩ := ne
    refine ⟨_,fits_approx w z (w j) a,?_⟩
    intro i hi
    have hd : ‖w j-w i‖ ≤ rad l :=
      key_close ((mem_cell.mp hj).trans (mem_cell.mp hi).symm)
    have hh := hsep j hj
    have hpos : 0 < ‖z-w j‖ :=
      pos_of_mul_pos_right ((rad_pos l).trans_le hh) hu.le
    have hf : ‖w j-w i‖ ≤ ‖z-w j‖/2 := by
      linarith [mul_le_mul_of_nonneg_right hb hpos.le]
    have hfrac := (div_le_iff₀ hpos).mpr (hd.trans hh)
    unfold potential
    rw [sub_sub_sub_cancel_right]
    exact (approxLog_error hpos hf).trans (by gcongr)
  · refine ⟨_,fits_const w 0,?_⟩
    exact fun i hi => False.elim (ne ⟨i,hi⟩)

theorem smooth_error (bal : Balanced w (grid w) L x) (z : ℂ) (a : ℝ)
    (r : ℕ) (hL : l+r ≤ L) (hu : 0 < u) (hb : u ≤ 1/2)
    (hs : Separate w z l t u) (P : ι → ℝ) (hP : Fits (features w) P)
    (hp : ∀ i ∈ square w l t, |potential w z a i - P i| ≤ 2*u^3) :
    |Disc (square w l t) x (fun i => potential w z a i - P i)| ≤
      (120 + 2*(Fintype.card ι : ℝ)/2^r)*u^3 := by
  induction r generalizing l t u P with
  | zero =>
    calc
      _ ≤ ∑ i ∈ square w l t, |x i*(potential w z a i - P i)| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ square w l t, 2*u^3 := by
        refine sum_le_sum fun i hi => ?_
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (bal.1 i)).trans (hp i hi)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, pow_zero, div_one]
        have hc : ((square w l t).card : ℝ) ≤ (Fintype.card ι : ℝ) := by
          exact_mod_cast card_le_univ (square w l t)
        linarith [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ u^3),
          show 0 < u^3 by positivity]
  | succ r ih =>
    let B : ℝ := (120+2*(Fintype.card ι : ℝ)/2^r)*(u/2)^3 + 5*(3*u^3)
    have he : 4*B = (120+2*(Fintype.card ι : ℝ)/2^(r+1))*u^3 := by
      unfold B; rw [pow_succ]; ring
    rw [← he]
    apply sum_four (by unfold B; positivity)
    intro v hv
    have hs' : Separate w z (l+1) v (u/2) := by
      intro i hi
      rw [rad_next]
      linarith [hs i (child_subset hv hi)]
    obtain ⟨Q,hQ,hq⟩ := local_approx hs' a (by positivity) (by linarith)
    have h1 := ih (by omega) (by positivity) (by linarith) hs' Q hQ hq
    have h2 : ∀ i ∈ square w (l+1) v, |Q i - P i| ≤ 3*u^3 := by
      intro i hi
      have e := abs_sub_le (Q i) (potential w z a i) (P i)
      rw [abs_sub_comm (Q i) (potential w z a i)] at e
      linarith [hq i hi, hp i (child_subset hv hi), show 0 < u^3 by positivity]
    have h3 := bal.2.2 (l+1) (by omega) v _ (hQ.sub hP) _ (by positivity : 0 ≤ 3*u^3) h2
    have eq : (fun i => potential w z a i - P i) =
        fun i => (potential w z a i - Q i) + (Q i - P i) := by funext; ring
    rw [eq, disc_add]
    exact (abs_add_le _ _).trans (add_le_add h1 h3)

end PQSP
