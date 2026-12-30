import Cloning.Cosines

/-!
# Real Hilbert space identities for the channel dilation test

These proofs use the real part of the inner product. The Cayley
transform works on the full finite space once a skew contraction
extending the prescribed column has been supplied. The block identities
for that extension are included here. The complex Gram completion and
existence of the positive square root are used in the paper.
-/

namespace Cloning.ReadoutDilation
noncomputable section
open scoped RealInnerProductSpace

section Cayley
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem columnOrthogonal (y z : E) (same : ‖y‖ = ‖z‖) :
    ⟪y - z, y + z⟫ = 0 := by
  rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, show ⟪z,y⟫ = ⟪y,z⟫ from real_inner_comm _ _, same]
  ring

theorem columnBound (h : ℝ) (y z : E) (same : ‖y‖ = ‖z‖) (angle : ⟪y,z⟫ ≤ h * ‖y‖ ^ 2) :
    (1 - h) * ‖y + z‖ ^ 2 ≤ (1 + h) * ‖y - z‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, ← same]
  linarith only [angle]

theorem equalNorm (x y : E) (skew : ⟪x,y⟫ = 0) : ‖x - y‖ = ‖x + y‖ := by
  have a : ‖x - y‖ ^ 2 = ‖x + y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_add_sq_real, skew]
    ring
  nlinarith only [a, norm_nonneg (x - y), norm_nonneg (x + y)]

theorem cayleyBound (h : ℝ) (x y : E) (skew : ⟪x,y⟫ = 0)
    (cost : (1 - h) * ‖x‖ ^ 2 ≤ (1 + h) * ‖y‖ ^ 2) :
    ⟪x + y, x - y⟫ ≤ h * ‖x + y‖ ^ 2 := by
  rw [inner_add_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    show ⟪y,x⟫ = ⟪x,y⟫ from real_inner_comm _ _, norm_add_sq_real, skew]
  linarith only [cost]

/-- The two-by-two skew block is isometric before compression. -/
theorem blockNorm (J D : E →ₗ[ℝ] E)
    (skew : ∀ x y, ⟪J x,y⟫ = -⟪x,J y⟫)
    (sym : ∀ x y, ⟪D x,y⟫ = ⟪x,D y⟫)
    (comm : ∀ y, J (D y) = D (J y))
    (squares : ∀ y, ‖J y‖^2 + ‖D y‖^2 = ‖y‖^2) (x y : E) :
    ‖J x - D y‖^2 + ‖D x - J y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, skew x (D y), comm, sym x (J y)]
  linarith only [squares x, squares y]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Compression by the two contractions preserves the norm bound. -/
theorem blockContraction (J D : E →ₗ[ℝ] E) (L : E →ₗ[ℝ] F) (A : F →ₗ[ℝ] E)
    (leL : ∀ x, ‖L x‖ ≤ ‖x‖) (leA : ∀ y, ‖A y‖ ≤ ‖y‖)
    (norms : ∀ x y, ‖J x - D y‖^2 + ‖D x - J y‖^2 = ‖x‖^2 + ‖y‖^2)
    (x : E) (y : F) :
    ‖J x - D (A y)‖^2 + ‖L (D x - J (A y))‖^2 ≤ ‖x‖^2 + ‖y‖^2 := by
  have hL := pow_le_pow_left₀ (norm_nonneg _) (leL (D x - J (A y))) 2
  have hA := pow_le_pow_left₀ (norm_nonneg _) (leA y) 2
  linarith only [hL, hA, norms x (A y)]

theorem blockSkew (J D : E →ₗ[ℝ] E) (L : E →ₗ[ℝ] F) (A : F →ₗ[ℝ] E)
    (skew : ∀ x, ⟪J x,x⟫ = 0)
    (sym : ∀ x y, ⟪D x,y⟫ = ⟪x,D y⟫)
    (adj : ∀ x y, ⟪L x,y⟫ = ⟪x,A y⟫) (x : E) (y : F) :
    ⟪J x - D (A y),x⟫ + ⟪L (D x - J (A y)),y⟫ = 0 := by
  rw [inner_sub_left, adj, inner_sub_left, skew, skew, sym x (A y),
    show ⟪D (A y),x⟫ = ⟪x,D (A y)⟫ from real_inner_comm _ _]
  ring

theorem blockColumn (J D : E →ₗ[ℝ] E) (L : E →ₗ[ℝ] F) (A : F →ₗ[ℝ] E)
    (x : E) : (J x - D (A 0), L (D x - J (A 0))) = (J x,L (D x)) := by
  simp

variable [FiniteDimensional ℝ E]

theorem plusBijective (K : E →ₗ[ℝ] E) (skew : ∀ w, ⟪K w,w⟫ = 0) :
    Function.Bijective (K + LinearMap.id : E →ₗ[ℝ] E) := by
  suffices inj : Function.Injective (K + LinearMap.id : E →ₗ[ℝ] E) from
    ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩
  intro a b hab
  have hz : K (a-b) + (a-b) = 0 := by
    change K a + a = K b + b at hab
    rw [map_sub]
    calc
      _ = (K a + a) - (K b + b) := by abel
      _ = 0 := sub_eq_zero.mpr hab
  have e := norm_add_sq_real (K (a-b)) (a-b)
  rw [skew, hz, norm_zero] at e
  have hn : ‖a-b‖ = 0 := by nlinarith only [e, sq_nonneg ‖K (a-b)‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

/-- A skew extension with the right bound gives an orthogonal map.
Every prescribed pair is matched by the same map. -/
theorem cayley (h : ℝ) (K : E →ₗ[ℝ] E) (skew : ∀ w, ⟪K w,w⟫ = 0)
    (cost : ∀ w, (1 - h) * ‖K w‖ ^ 2 ≤ (1 + h) * ‖w‖ ^ 2) :
    ∃ U : E →ₗ[ℝ] E, Function.Bijective U ∧ (∀ v, ‖U v‖ = ‖v‖) ∧
      (∀ v, ⟪v,U v⟫ ≤ h * ‖v‖ ^ 2) ∧
      ∀ y z, K (y - z) = y + z → U y = z := by
  let J : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective (K + LinearMap.id) (plusBijective K skew)
  let U : E →ₗ[ℝ] E := (K - LinearMap.id).comp J.symm.toLinearMap
  have graph (v : E) : U (K v + v) = K v - v := by
    change K (J.symm (J v)) - J.symm (J v) = K v - v
    rw [J.symm_apply_apply]
  have iso (v : E) : ‖U v‖ = ‖v‖ := by
    obtain ⟨w, hw⟩ := J.surjective v
    change K w + w = v at hw
    rw [← hw, graph]
    exact equalNorm _ _ (skew w)
  have inj : Function.Injective U := by
    intro a b eq
    have n : ‖a-b‖ = 0 := by rw [← iso, map_sub, eq, sub_self, norm_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp n)
  refine ⟨U, ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩, iso, ?_, ?_⟩
  · intro v
    obtain ⟨w, hw⟩ := J.surjective v
    change K w + w = v at hw
    rw [← hw, graph]
    exact cayleyBound h _ _ (skew w) (cost w)
  · intro y z eq
    have hx := graph (y-z)
    rw [eq, show y+z+(y-z) = y+y by abel, show y+z-(y-z) = z+z by abel, map_add] at hx
    have hz : (2 : ℝ) • (U y - z) = 0 := by
      rw [two_smul, show U y-z+(U y-z) = U y+U y-(z+z) by abel, hx, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (by norm_num))

end Cayley

section Swap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def swapU (U : E ≃ₗᵢ[ℝ] E) (v : E × E) : E × E := (U v.2, U.symm v.1)

theorem swapU_involution (U : E ≃ₗᵢ[ℝ] E) (v : E × E) :
    swapU U (swapU U v) = v := by simp [swapU]

def pair (v w : E × E) : ℝ := ⟪v.1,w.1⟫ + ⟪v.2,w.2⟫

theorem inverseIdentity (U : E ≃ₗᵢ[ℝ] E) (x y : E) : ⟪x,U.symm y⟫ = ⟪U x,y⟫ := by
  rw [← U.inner_map_map x (U.symm y), U.apply_symm_apply]

theorem reflectionBound (h : ℝ) (U : E ≃ₗᵢ[ℝ] E)
    (le : ∀ x, ⟪x,U x⟫ ≤ h * ‖x‖^2) (v : E × E) :
    pair (Prod.swap v) (swapU U v) ≤ h * pair v v := by
  simp only [pair, Prod.fst_swap, Prod.snd_swap, swapU, inverseIdentity,
    real_inner_self_eq_norm_sq]
  rw [show ⟪U v.1,v.1⟫ = ⟪v.1,U v.1⟫ from real_inner_comm _ _]
  linarith only [le v.1, le v.2]

theorem firstCompression (u x : E) :
    pair (u,x) (Prod.swap (u,x)) = 2 * ⟪u,x⟫ := by
  change ⟪u,x⟫ + ⟪x,u⟫ = _
  rw [show ⟪x,u⟫ = ⟪u,x⟫ from real_inner_comm _ _]
  ring

theorem secondCompression (U : E ≃ₗᵢ[ℝ] E) (v y z : E) (matchY : U y = z) :
    pair (v,y) (swapU U (v,y)) = 2 * ⟪v,z⟫ := by
  change ⟪v,U y⟫ + ⟪y,U.symm v⟫ = _
  rw [inverseIdentity, matchY, show ⟪z,v⟫ = ⟪v,z⟫ from real_inner_comm _ _]
  ring

theorem sameOverlap (u v x y : E) (m : ⟪u,v⟫ = ⟪x,y⟫) :
    pair (u,x) (v,y) = 2 * ⟪u,v⟫ := by
  change ⟪u,v⟫ + ⟪x,y⟫ = _
  rw [m]
  ring

theorem spareColumn {h : ℝ} (hh : -1 ≤ h) (v : E) :
    ⟪-v,v⟫ ≤ h * ‖v‖^2 := by
  rw [inner_neg_left, real_inner_self_eq_norm_sq]
  nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg ‖v‖)]

theorem planeBudget (a b c d : E) :
    2 * (⟪a,c⟫ + ⟪b,d⟫) ≤ ‖a‖^2 + ‖b‖^2 + ‖c‖^2 + ‖d‖^2 := by
  nlinarith only [norm_sub_sq_real a c, norm_sub_sq_real b d, sq_nonneg ‖a-c‖,
    sq_nonneg ‖b-d‖]

end Swap

theorem halfGap {r : ℝ} (half : 2*r^2 - 1 = 3/4) : r^2 = 7/8 := by
  linarith

theorem witnessLimit {a b r : ℝ} (ha : a^2 + b^2 = 1) (hr : r^2 = 7) :
    (r * a + b)^2 ≤ 8 := by
  have a7 : a^2 * r^2 = 7*a^2 := by rw [hr]; ring
  have b7 : b^2 * r^2 = 7*b^2 := by rw [hr]; ring
  nlinarith only [a7, b7, ha, sq_nonneg (a - b * r)]

theorem thresholdExample {r : ℝ} (hr : r^2 = 7) (hp : 0 < r) :
    1 < 4/5 + 3/(5*r) := by
  have h : r < 3 := by nlinarith
  have low : (1:ℝ)/5 < 3/(5*r) := by
    rw [lt_div_iff₀ (show 0 < 5*r by positivity)]
    linarith only [h]
  linarith only [low]

theorem countSlots (n : ℕ) : 4 * (3*n + n) = 16*n := by omega

end
end Cloning.ReadoutDilation
