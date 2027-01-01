import Ratios

/-! Comparison of reflected second differences at consecutive fixed
resolutions. An error from omitted variables and a finite family of
delayed coarse terms are paid separately. -/
noncomputable section
namespace YangMills.Refinement
open YangMills.Ratios Finset

def square (d : ℕ → ℝ) (k n : ℕ) :=
  ∑ i ∈ range k, ∑ j ∈ range k, d (n+i+j)

theorem sum_first (x : ℕ → ℝ) (k n : ℕ) :
    (∑ i ∈ range k, Dec x (n+i)) = x n - x (n+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,← Nat.add_assoc]
    unfold Dec
    ring

theorem telescope (x : ℕ → ℝ) (k n : ℕ) :
    square (Dec (Dec x)) k n = x n - 2*x (n+k) + x (n+k+k) := by
  unfold square
  simp_rw [sum_first]
  rw [Finset.sum_sub_distrib, sum_first]
  have shift : ∑ i ∈ range k, Dec x (n+i+k) = x (n+k) - x (n+k+k) := by
    convert sum_first x k (n+k) using 1
    exact Finset.sum_congr rfl fun i _ => by rw [show n+i+k=n+k+i by omega]
  rw [shift]
  ring

theorem positive {d : ℕ → ℝ} (hd : ∀ i, 0 ≤ d i) (k n : ℕ) :
    0 ≤ square d k n :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hd _

theorem corner {d : ℕ → ℝ} (hd : ∀ i, 0 ≤ d i) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    d n ≤ square d k n := by
  have z := Finset.mem_range.mpr hk
  let row := fun i => ∑ j ∈ range k, d (n+i+j)
  have h (i : ℕ) : 0 ≤ row i := Finset.sum_nonneg fun _ _ => hd _
  calc
    _ = d (n+0+0) := by simp
    _ ≤ row 0 := Finset.single_le_sum (f:=fun j => d (n+0+j)) (fun _ _ => hd _) z
    _ ≤ _ := Finset.single_le_sum (f:=row) (fun i _ => h i) z

theorem power {d : ℕ → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (step : ∀ j, d (j+1) ≤ q*d j) (n k : ℕ) :
    d (n+k) ≤ q^k * d n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, pow_succ', mul_assoc]
    exact (step _).trans (mul_le_mul_of_nonneg_left ih hq)

theorem slide {d : ℕ → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (step : ∀ j, d (j+1) ≤ q*d j) (n k : ℕ) :
    square d k (n+k) ≤ q^k * square d k n := by
  unfold square
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [show n+k+i+j=n+i+j+k by omega]
  exact power hq step _ _

/-- A power bound only on a subgrid controls every successive ratio.
The proof also covers a vanishing first term. -/
theorem subgrid {d : ℕ → ℝ} (shape : LogConvex d) {q B : ℝ}
    (hq : 0 < q) {L : ℕ} (step : 0 < L)
    (bound : ∀ n, d (L*n) ≤ q^(L*n)*B) (j : ℕ) :
    d (j+1) ≤ q*d j := by
  by_contra! bad
  have pos : 0 < d j := by
    rcases (shape.1 j).eq_or_lt with h|h
    · have s := shape.2 j
      rw [← h,zero_mul] at s
      rw [← h,mul_zero] at bad
      exact False.elim ((not_lt_of_ge s) (sq_pos_of_pos bad))
    exact h
  let t := d (j+1)/d j
  have ht : q < t := (lt_div_iff₀ pos).mpr bad
  have p := hq.trans ht
  have cv : LogConvex (fun i => d (j+i)) :=
    ⟨fun _ => shape.1 _,fun i => by simpa only [Nat.add_assoc] using shape.2 (j+i)⟩
  have b : t * d (j+0) ≤ d (j+1) := by
    rw [Nat.add_zero]
    exact le_of_eq (div_mul_cancel₀ _ pos.ne')
  let u := L*j-j
  have ju : j+u = L*j := by
    have le : j ≤ L*j := by simpa only [one_mul] using Nat.mul_le_mul_right j (show 1 ≤ L from step)
    unfold u
    omega
  apply incompatible (pow_pos hq L) (pow_lt_pow_left₀ ht hq.le step.ne')
    (mul_pos (pow_pos p u) pos) (b:=q^(L*j)*B)
  intro n
  have lo := (growth cv p.le b (L*n+u)).1
  have hi := bound (n+j)
  rw [Nat.mul_add] at hi
  rw [show j+(L*n+u)=L*n+L*j by omega, Nat.add_zero] at lo
  rw [← pow_mul, ← pow_mul,← mul_assoc, ← pow_add,← mul_assoc, ← pow_add]
  exact lo.trans hi

/-- A coarse shell can lose l units at its two ends. Its coefficient
includes the compensating inverse power. The budget is independent of n. -/
def Paid (X : Set (ℕ → ℝ)) (q B : ℝ) (n : ℕ) (z : ℝ) : Prop :=
  ∃ (S : Finset ℕ) (y : ℕ → ℕ → ℝ) (w : ℕ → ℝ) (l : ℕ → ℕ),
    (∀ i ∈ S, y i ∈ X ∧ 0 ≤ w i ∧ l i ≤ n) ∧
    (∑ i ∈ S, w i * y i 0) ≤ B ∧
    z ≤ (∑ i ∈ S, w i * (q^(l i) * y i (n-l i))) + q^n*B

theorem paid {X : Set (ℕ → ℝ)} {q B z : ℝ} {n : ℕ}
    (hq : 0 ≤ q) (h : Paid X q B n z)
    (decay : ∀ y ∈ X, ∀ i, y (i+1) ≤ q*y i) :
    z ≤ q^n*(B+B) := by
  obtain ⟨S,y,w,l,hyp,budget,up⟩ := h
  rw [mul_add]
  refine up.trans (add_le_add ?_ le_rfl)
  apply le_trans _ (mul_le_mul_of_nonneg_left budget (pow_nonneg hq n))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨hy,hw,hl⟩ := hyp i hi
  have h1 := power hq (decay (y i) hy) 0 (n-l i)
  rw [Nat.zero_add] at h1
  rw [mul_left_comm (q^n)]
  apply mul_le_mul_of_nonneg_left _ hw
  apply le_trans (mul_le_mul_of_nonneg_left h1 (pow_nonneg hq (l i))) _
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hl]

structure Levels (X : ℕ → Set (ℕ → ℝ)) (q : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 < q i
  shape : ∀ i, ∀ d ∈ X i, LogConvex d
  base : ∀ d ∈ X 0, ∃ B : ℝ, ∀ n : ℕ, d n ≤ q 0 ^ n * B
  next : ∀ i, ∀ d ∈ X (i+1), ∃ (L : ℕ) (B : ℝ), 0 < L ∧ q i = q (i+1)^L ∧
    ∀ n : ℕ, Paid (X i) (q i) B n (square d L (L*n))

theorem promote {X : ℕ → Set (ℕ → ℝ)} {q : ℕ → ℝ} (levels : Levels X q)
    (i : ℕ) : ∀ d ∈ X i, ∀ j, d (j+1) ≤ q i * d j := by
  induction i with
  | zero =>
    intro d hd
    obtain ⟨B,b⟩ := levels.base d hd
    exact subgrid (levels.shape _ _ hd) (levels.pos _) (L:=1) (by decide) (fun n => b _)
  | succ i ih =>
    intro d hd
    obtain ⟨L,B,hL,atScale,cost⟩ := levels.next i d hd
    have cv := levels.shape _ _ hd
    apply subgrid cv (levels.pos _) hL (B:=B+B)
    intro n
    apply (corner cv.1 hL (L*n)).trans
    have h := paid (levels.pos i).le (cost n) ih
    rw [atScale,← pow_mul] at h
    exact h

def Matches (X : ℕ → Set (ℕ → ℝ)) (q : ℕ → ℝ) (r : ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ j, ∀ ε : ℝ, 0 < ε → ∃ (i k n : ℕ) (d : ℕ → ℝ), d ∈ X i ∧ q i ^ k ≤ r ∧
    square d k n ≤ Dec a j + ε ∧ Dec a (j+1) ≤ square d k (n+k) + ε

theorem matched {X : ℕ → Set (ℕ → ℝ)} {q : ℕ → ℝ} {r : ℝ} {a : ℕ → ℝ}
    (levels : Levels X q) (hr : 0 < r) (hit : Matches X q r a) (j : ℕ) :
    Dec a (j+1) ≤ r * Dec a j := by
  by_contra! bad
  let ε := (Dec a (j+1)-r*Dec a j)/(2*(1+r))
  have he : 0 < ε := div_pos (sub_pos.mpr bad) (by positivity)
  obtain ⟨i,k,n,d,hd,hk,u,v⟩ := hit j ε he
  have s := slide (levels.pos i).le (promote levels i d hd) n k
  have u1 := (mul_le_mul_of_nonneg_right hk (positive (levels.shape i d hd).1 k n)).trans (mul_le_mul_of_nonneg_left u hr.le)
  have eq : ε*(2*(1+r)) = Dec a (j+1)-r*Dec a j := div_mul_cancel₀ _ (by positivity)
  linarith only [eq,he,bad,v,s,u1]

#print axioms sum_first
#print axioms telescope
#print axioms positive
#print axioms corner
#print axioms power
#print axioms slide
#print axioms subgrid
#print axioms paid
#print axioms promote
#print axioms matched
end YangMills.Refinement
