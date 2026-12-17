import CQC.Blocks

/-! Relative entropy under pinching, from a two-basis resolvent comparison.
The spectral bases are complete, and weights may vanish. -/

noncomputable section
namespace CQC.Entropy

open Finset Set
open scoped InnerProductSpace ComplexConjugate Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A B I J : Type*} [Fintype A] [Fintype B] [Fintype I] [Fintype J]

namespace Pinch

/-- Coordinates of the test in the bases of the original states. -/
def compose (f : A → J → ℂ) (g : B → I → ℂ) (w : J → I → ℂ) (a : A) (b : B) :=
  ∑ i, g b i * ∑ j, f a j * w j i

omit [Fintype A] [Fintype B] in
theorem compose_swap (f : A → J → ℂ) (g : B → I → ℂ) (w : J → I → ℂ) (a : A) (b : B) :
    compose f g w a b = compose g f (fun i j => w j i) b a := by
  unfold compose
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

def col (f : A → J → ℂ) (l : A → ℝ) (j k : J) : ℂ :=
  ∑ a, (l a : ℂ) * (conj (f a j) * f a k)

def diag (f : A → J → ℂ) (l : A → ℝ) (j : J) : ℝ :=
  ∑ a, l a * ‖f a j‖^2

omit [Fintype J] in
theorem col_self (f : A → J → ℂ) (l : A → ℝ) (j : J) :
    col f l j j = (diag f l j : ℂ) := by
  simp only [col, diag, Complex.conj_mul']
  push_cast
  rfl

/-- Only entries joined by a common output block need to be orthogonal. -/
def Aligned (f : A → J → ℂ) (l : A → ℝ) (h : J → I → ℂ) : Prop :=
  ∀ i j k, h j i ≠ 0 → h k i ≠ 0 → j ≠ k → col f l j k = 0

def IsometryCols (g : B → I → ℂ) : Prop :=
  ∀ i k, (∑ b, conj (g b i) * g b k) = if i = k then (1:ℂ) else 0

theorem expand (f : A → J → ℂ) (l : A → ℝ) (x y : J → ℂ) :
    (∑ a, (l a : ℂ) * (conj (∑ j, f a j * x j) * (∑ k, f a k * y k))) =
    ∑ j, ∑ k, col f l j k * (conj (x j) * y k) := by
  simp only [map_sum, map_mul, col, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun a _ => by ring

theorem preserve {g : B → I → ℂ} (hg : IsometryCols g) (x y : I → ℂ) :
    (∑ b, conj (∑ i, g b i * x i) * (∑ j, g b j * y j)) =
    ∑ i, conj (x i) * y i := by
  classical
  have h := expand g (fun _ => 1) x y
  have he : ∀ i j, col g (fun _ => 1) i j = if i = j then (1:ℂ) else 0 :=
    fun i j => by simpa [col] using hg i j
  simpa [he] using h

omit [Fintype I] in
theorem block_dot {f : A → J → ℂ} {l : A → ℝ} {h : J → I → ℂ}
    (hf : Aligned f l h) (i : I) (x y : J → ℂ)
    (hx : ∀ j, h j i = 0 → x j = 0) (hy : ∀ j, h j i = 0 → y j = 0) :
    (∑ a, (l a : ℂ) * (conj (∑ j, f a j * x j) * (∑ k, f a k * y k))) =
    ∑ j, (diag f l j : ℂ) * (conj (x j) * y j) := by
  rw [expand]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single j]
  · rw [col_self]
  · intro k _ hk
    by_cases hj : h j i = 0
    · simp [hx j hj]
    by_cases hi : h k i = 0
    · simp [hy k hi]
    rw [hf i j k hj hi (Ne.symm hk), zero_mul]
  · simp

theorem dot {f : A → J → ℂ} {l : A → ℝ} {h : J → I → ℂ}
    {g : B → I → ℂ} (hf : Aligned f l h) (hg : IsometryCols g)
    {x y : J → I → ℂ}
    (hx : ∀ j i, h j i = 0 → x j i = 0) (hy : ∀ j i, h j i = 0 → y j i = 0) :
    (∑ a, ∑ b, l a * (conj (compose f g x a b) * compose f g y a b).re) =
    ∑ j, ∑ i, diag f l j * (conj (x j i) * y j i).re := by
  suffices hdot :
      (∑ a, ∑ b, (l a : ℂ) * (conj (compose f g x a b) * compose f g y a b)) =
      ∑ j, ∑ i, (diag f l j : ℂ) * (conj (x j i) * y j i) by
    simpa only [Complex.re_sum, Complex.re_ofReal_mul] using congrArg Complex.re hdot
  have step (a : A) :
      (∑ b, (l a : ℂ) * (conj (compose f g x a b) * compose f g y a b)) =
      ∑ i, (l a : ℂ) * (conj (∑ j, f a j * x j i) * ∑ j, f a j * y j i) := by
    rw [← mul_sum,← mul_sum]
    exact congrArg (fun c : ℂ => (l a : ℂ) * c) (preserve hg
      (fun i => ∑ j, f a j * x j i) (fun i => ∑ j, f a j * y j i))
  simp_rw [step]
  rw [sum_comm,sum_comm (s := (univ : Finset J))]
  exact sum_congr rfl fun i _ => block_dot hf i (fun j => x j i) (fun j => y j i)
    (fun j => hx j i) (fun j => hy j i)

theorem square {f : A → J → ℂ} {l : A → ℝ} {h : J → I → ℂ}
    {g : B → I → ℂ} (hf : Aligned f l h) (hg : IsometryCols g)
    {x : J → I → ℂ} (hx : ∀ j i, h j i = 0 → x j i = 0) :
    (∑ a, ∑ b, l a * ‖compose f g x a b‖^2) =
    ∑ j, ∑ i, diag f l j * ‖x j i‖^2 := by
  have hn (z : ℂ) : (conj z*z).re = ‖z‖^2 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  simpa only [hn] using dot hf hg hx hx

def left (U : OrthonormalBasis A ℂ E) (W : OrthonormalBasis J ℂ E) (a : A) (j : J) :=
  ⟪W j, U a⟫_ℂ

def right (V : OrthonormalBasis B ℂ E) (R : OrthonormalBasis I ℂ E) (b : B) (i : I) :=
  ⟪V b, R i⟫_ℂ

theorem left_iso (U : OrthonormalBasis A ℂ E) (W : OrthonormalBasis J ℂ E) :
    IsometryCols (left U W) := by
  intro i j
  simp only [left, inner_conj_symm]
  simp_rw [mul_comm (⟪U _,W i⟫_ℂ)]
  rw [U.sum_inner_mul_inner]
  simpa only [eq_comm] using (orthonormal_iff_ite.mp W.orthonormal j i)

theorem right_iso (V : OrthonormalBasis B ℂ E) (R : OrthonormalBasis I ℂ E) :
    IsometryCols (right V R) := by
  intro i j
  simp only [right, inner_conj_symm, V.sum_inner_mul_inner]
  exact orthonormal_iff_ite.mp R.orthonormal i j

theorem compose_overlap (U : OrthonormalBasis A ℂ E) (W : OrthonormalBasis J ℂ E)
    (V : OrthonormalBasis B ℂ E) (R : OrthonormalBasis I ℂ E) (a : A) (b : B) :
    compose (left U W) (right V R) (left W R) a b = ⟪V b, U a⟫_ℂ := by
  simp only [compose,left,right]
  simp_rw [mul_comm ⟪W _, U a⟫_ℂ, W.sum_inner_mul_inner, R.sum_inner_mul_inner]

def score (h w : J → I → ℂ) (p : J → ℝ) (q : I → ℝ) (t : ℝ) : ℝ :=
  2*(∑ j, ∑ i, p j * (conj (h j i)*w j i).re)
  - (1-t)*(∑ j, ∑ i, p j * ‖w j i‖^2) - t*(∑ j, ∑ i, q i * ‖w j i‖^2)

theorem score_terms (h w : J → I → ℂ) (p : J → ℝ) (q : I → ℝ) (t : ℝ) :
    score h w p q t = ∑ j, ∑ i, (2 * p j * (conj (h j i) * w j i).re -
      (1-t)*p j*‖w j i‖^2 - t*q i*‖w j i‖^2) := by
  simp only [score, mul_assoc, mul_sum, sum_sub_distrib]

theorem score_eq {f : A → J → ℂ} {l : A → ℝ} {h : J → I → ℂ}
    {g : B → I → ℂ} {m : B → ℝ} (hf : Aligned f l h)
    (hg : Aligned g m (fun i j => h j i)) (hi : IsometryCols f) (hj : IsometryCols g)
    {w : J → I → ℂ} (hw : ∀ j i, h j i = 0 → w j i = 0) (t : ℝ) :
    score (compose f g h) (compose f g w) l m t = score h w (diag f l) (diag g m) t := by
  have hs : (∑ a, ∑ b, m b * ‖compose f g w a b‖^2) =
      ∑ j, ∑ i, diag g m i * ‖w j i‖^2 := by
    rw [sum_comm, sum_comm (s := (univ : Finset J))]
    simp_rw [compose_swap f g w]
    exact square hg hi (x := fun i j => w j i) (fun i j => hw j i)
  unfold score
  rw [dot hf hj (x := h) (fun _ _ a => a) hw, square hf hj hw, hs]

def test (h : J → I → ℂ) (p : J → ℝ) (q : I → ℝ) (t : ℝ) (j : J) (i : I) :=
  ((p j / ((1-t)*p j+t*q i) : ℝ) : ℂ) * h j i

theorem attain {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : t ∈ Ioo (0:ℝ) 1) (h : ℂ) :
    let w := ((p/((1-t)*p+t*q) : ℝ) : ℂ)*h
    2 * p * (conj h*w).re - (1-t)*p*‖w‖^2 - t*q*‖w‖^2 =
      p * ‖h‖^2 / mix t (q/p) := by
  dsimp only
  rcases hp.eq_or_lt with ha | ha
  · simp [←ha]
  have hd : 0 < (1-t)*p+t*q :=
    add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) ha) (mul_nonneg ht.1.le hq)
  have he : mix t (q/p) = ((1-t)*p+t*q)/p := by
    unfold mix
    field_simp
  rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,he]
  field_simp
  ring

theorem score_le_curve (U : OrthonormalBasis A ℂ E) (V : OrthonormalBasis B ℂ E)
    {l : A → ℝ} {m : B → ℝ} (hl : ∀ a, 0 ≤ l a) (hm : ∀ b, 0 ≤ m b)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (w : A → B → ℂ) :
    score (left U V) w l m t ≤ curve (weights U V l) (fun j => m j.2 / l j.1) t := by
  rw [score_terms, curve, Fintype.sum_prod_type]
  exact sum_le_sum fun j _ => sum_le_sum fun i _ =>
    modular_entry ht (hl j) (hm i) (left U V j i) (w j i)

theorem test_score (U : OrthonormalBasis A ℂ E) (V : OrthonormalBasis B ℂ E)
    {l : A → ℝ} {m : B → ℝ} (hl : ∀ a, 0 ≤ l a) (hm : ∀ b, 0 ≤ m b)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    score (left U V) (test (left U V) l m t) l m t =
      curve (weights U V l) (fun j => m j.2 / l j.1) t := by
  rw [score_terms, curve, Fintype.sum_prod_type]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ =>
    attain (hl j) (hm i) ht (left U V j i)

theorem resolvent (U : OrthonormalBasis A ℂ E) (V : OrthonormalBasis B ℂ E)
    (W : OrthonormalBasis J ℂ E) (R : OrthonormalBasis I ℂ E)
    {l : A → ℝ} {m : B → ℝ} (hl : ∀ a, 0 ≤ l a) (hm : ∀ b, 0 ≤ m b)
    (hf : Aligned (left U W) l (left W R))
    (hg : Aligned (right V R) m (right R W))
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    let p := born W U l
    let q := born R V m
    curve (weights W R p) (fun j => q j.2 / p j.1) t ≤
      curve (weights U V l) (fun j => m j.2 / l j.1) t := by
  dsimp only
  let w := test (left W R) (born W U l) (born R V m) t
  have hw : ∀ j i, left W R j i = 0 → w j i = 0 := fun j i h => by simp [w,test,h]
  have hq : diag (right V R) m = born R V m := by
    funext i
    refine sum_congr rfl fun b _ => ?_
    unfold right
    rw [← inner_conj_symm (R i) (V b), RCLike.norm_conj]
  have hs := score_eq hf hg (left_iso U W) (right_iso V R) hw t
  rw [hq, show diag (left U W) l = born W U l by rfl] at hs
  have he : compose (left U W) (right V R) (left W R) = left U V := by
    funext a b
    exact compose_overlap U W V R a b
  rw [he] at hs
  rw [← test_score W R (born_nonneg W U hl) (born_nonneg R V hm) ht, ← hs]
  exact score_le_curve U V hl hm ht _

/-- Keeping a diagonal of the pinched state that respects its blocks
does not change those outcome probabilities. -/
theorem coarse (U : OrthonormalBasis A ℂ E) (W : OrthonormalBasis J ℂ E)
    (R : OrthonormalBasis I ℂ E) {l : A → ℝ}
    (hf : Aligned (left U W) l (left W R)) :
    born R W (born W U l) = born R U l := by
  funext i
  have h := block_dot hf i (fun j => left W R j i) (fun j => left W R j i)
    (fun _ t => t) (fun _ t => t)
  have hn (z : ℂ) : (conj z*z).re = ‖z‖^2 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have h1 := congrArg Complex.re h
  simp only [Complex.re_sum, Complex.re_ofReal_mul, hn] at h1
  have hw (a : A) : ∑ j, left U W a j * left W R j i = ⟪R i,U a⟫_ℂ := by
    unfold left
    simp_rw [mul_comm ⟪W _,U a⟫_ℂ, W.sum_inner_mul_inner]
  simp_rw [hw] at h1
  exact h1.symm

theorem supports (U : OrthonormalBasis A ℂ E) (W : OrthonormalBasis J ℂ E)
    {l : A → ℝ} (hl : ∀ a, 0 ≤ l a) : Supported U W l (born W U l) := by
  intro a j ha h
  exact lt_of_lt_of_le (mul_pos (lt_of_le_of_ne (hl a) (Ne.symm ha))
      (sq_pos_of_pos (norm_pos_iff.mpr h)))
    (single_le_sum (f := fun i => l i * ‖⟪W j,U i⟫_ℂ‖^2)
      (fun i _ => mul_nonneg (hl i) (sq_nonneg _)) (mem_univ a))

private theorem support_weights (U : OrthonormalBasis A ℂ E) (V : OrthonormalBasis B ℂ E)
    {l : A → ℝ} {m : B → ℝ} (hl : ∀ a, 0 ≤ l a) (h : Supported U V l m) :
    ∀ j : A × B, weights U V l j ≠ 0 → 0 < l j.1 ∧ 0 < m j.2 := by
  rintro ⟨a,b⟩ hx
  have ha : l a ≠ 0 := fun e => hx (by simp [weights,e])
  have hb : ⟪V b,U a⟫_ℂ ≠ 0 := fun e => hx (by simp [weights,e])
  exact ⟨lt_of_le_of_ne (hl a) (Ne.symm ha),h a b ha hb⟩

theorem divergence (U : OrthonormalBasis A ℂ E) (V : OrthonormalBasis B ℂ E)
    {l : A → ℝ} {m : B → ℝ} (hl : ∀ a, 0 ≤ l a) (h : Supported U V l m) :
    (∑ j : A × B, -weights U V l j * Real.log (m j.2 / l j.1)) = quantumD U V l m := by
  calc
    _ = ∑ j : A × B, weights U V l j * (Real.log (l j.1) - Real.log (m j.2)) := by
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : weights U V l j = 0
      · simp [hj]
      rcases support_weights U V hl h j hj with ⟨h1,h2⟩
      rw [Real.log_div h2.ne' h1.ne']
      ring
    _ = quantumD U V l m := by
      simp only [quantumD,Fintype.sum_prod_type,weights,mul_sub,sum_sub_distrib]
      congr 1
      · simp only [← sum_mul, ← mul_sum, V.sum_sq_norm_inner, U.orthonormal.1, one_pow, mul_one]
      · rw [sum_comm]
        simp only [born, sum_mul]

/-- Contraction for a common pinching in spectral coordinates.
W,R are the adapted output eigenbases. Their columns can overlap
only inside a common block. The two Aligned hypotheses ask for
diagonal matrix elements within the relevant blocks. -/
theorem pinching_dpi (U : OrthonormalBasis A ℂ E) (V : OrthonormalBasis B ℂ E)
    (W : OrthonormalBasis J ℂ E) (R : OrthonormalBasis I ℂ E)
    {l : A → ℝ} {m : B → ℝ} (hl : ∀ a, 0 ≤ l a) (hm : ∀ b, 0 ≤ m b)
    (hs : Supported U V l m) (hf : Aligned (left U W) l (left W R))
    (hg : Aligned (right V R) m (right R W)) :
    quantumD W R (born W U l) (born R V m) ≤ quantumD U V l m := by
  have hp := born_nonneg W U hl
  have hq := born_nonneg R V hm
  have hsp : Supported W R (born W U l) (born R V m) := by
    intro j i h1 h2
    apply measured_support R hm hs
    rw [← coarse U W R hf]
    exact (supports W R hp j i h1 h2).ne'
  have hww := support_weights W R hp hsp
  have huu := support_weights U V hl hs
  rw [← divergence W R hp hsp, ← divergence U V hl hs]
  refine log_comparison (fun _ => div_nonneg (hq _) (hp _))
    (fun _ => div_nonneg (hm _) (hl _))
    (fun j hj => div_pos (hww j hj).2 (hww j hj).1)
    (fun j hj => div_pos (huu j hj).2 (huu j hj).1)
    ?_ (fun _ ht => resolvent U V W R hl hm hf hg ht)
  rw [weights_sum W.orthonormal, weights_sum U.orthonormal,born_sum W U.orthonormal]

omit [Fintype I] [Fintype B] [Fintype J] in
def Transverse (V : OrthonormalBasis B ℂ E) (W : OrthonormalBasis J ℂ E)
    (R : OrthonormalBasis I ℂ E) : Prop :=
  ∀ i k j b, ⟪R i,W j⟫_ℂ ≠ 0 → ⟪R k,W j⟫_ℂ ≠ 0 →
    ⟪V b,R i⟫_ℂ ≠ 0 → ⟪V b,R k⟫_ℂ ≠ 0 → i = k

/-- The two adapted spectral bases V,W intersect in a grid R. The
only hypotheses on the eigenvalues are positivity (including zero)
and diagonality of the pinched blocks in the given adapted bases.
Both dephasings may use different block sizes. -/
theorem entropy_square (U : OrthonormalBasis A ℂ E) (V : OrthonormalBasis B ℂ E)
    (W : OrthonormalBasis J ℂ E) (R : OrthonormalBasis I ℂ E)
    {l : A → ℝ} (hl : ∀ a, 0 ≤ l a)
    (hv : Aligned (left U V) l (left V R))
    (hw : Aligned (left U W) l (left W R)) (h : Transverse V W R) :
    bits (born R U l) + bits l ≤ bits (born V U l) + bits (born W U l) := by
  have ht : Aligned (right V R) (born V U l) (right R W) := by
    intro j i k hi hk hik
    apply sum_eq_zero
    intro b _
    by_cases h1 : ⟪V b,R i⟫_ℂ = 0
    · simp [right,h1]
    by_cases h2 : ⟪V b,R k⟫_ℂ = 0
    · simp [right,h2]
    exact (hik (h i k j b hi hk h1 h2)).elim
  have h1 := pinching_dpi U V W R hl (born_nonneg V U hl)
    (supports U V hl) hw ht
  rw [relative_pinching, coarse U V R hv, ← coarse U W R hw, relative_pinching,
      coarse U W R hw] at h1
  unfold bits
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [h1]) (Real.log_pos (by norm_num : (1:ℝ)<2)).le

end Pinch
end CQC.Entropy
