import CQC.BoxRelease
import CQC.BoxSplit

/-! Separating the two higher terms in the rescaled comparison.
Only x must be nonzero. No bound on the unscaled quotient U is
assumed. -/
noncomputable section
namespace CQC.Cover.Boxes
open Matrix CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Testing CQC.Testing.Trial
open scoped Matrix ComplexOrder

def top (U V : Mat B) (a f g : ℝ) :=
  a • U + f • V + g • symmProd U V

def ceiling (x z a f g : ℝ) :=
  |g| + |a-z*g| + x * |f-g| + x * |z*g-a-z*f|

theorem higher_expand (U V : Mat B) (x z a f g : ℝ) :
    let X := x • (U+1)
    let Z := expanded V z
    x • top U V a f g =
      g • symmProd X Z + (a-z*g) • X + (x*(f-g)) • Z + (x*(z*g-a-z*f)) • (1:Mat B) := by
  simp only [top,expanded,symmProd,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,
    Matrix.mul_add,Matrix.one_mul,Matrix.mul_one]
  module

theorem top_star {U V : Mat B} (hu : U.IsHermitian) (hv : V.IsHermitian)
    (a f g : ℝ) : (top U V a f g).IsHermitian :=
  ((scale_herm hu _).add (scale_herm hv _)).add (scale_herm (prod_star hu hv) _)

theorem higher_bound {U V : Mat B} {x z : ℝ} (hx : 0 < x) (hX : Size (x • (U+1)) 1)
    (hZ : Size (expanded V z) 1) (a f g : ℝ) :
    Size (x • top U V a f g) (ceiling x z a f g) := by
  rw [higher_expand]
  apply (((((jordan_size hX hZ).scale g).add (hX.scale (a-z*g))).add
    (hZ.scale (x*(f-g)))).add (Size.one.scale (x*(z*g-a-z*f)))).weaken
  simp only [mul_one,abs_mul,abs_of_pos hx,ceiling,le_refl]

theorem add_one_star {U : Mat B} (hu : U.IsHermitian) :
    (U+1).IsHermitian := by rw [IsHermitian,conjTranspose_add,conjTranspose_one,hu.eq]

theorem inverse_bound {U : Mat B} {x : ℝ} (hx : 0 < x) (hX : Size (x • U) 1) :
    Size U (1/x) := by
  have he := hX.scale x⁻¹
  rwa [smul_smul,inv_mul_cancel₀ hx.ne',one_smul,abs_of_pos (inv_pos.mpr hx),mul_one,
    ← one_div] at he

theorem higher_jordan {C U K : Mat B} (hc : C.PosSemidef)
    (hu : U.IsHermitian) (hk : K.IsHermitian) {x b : ℝ} (hx : 0 < x)
    (hX : Size (x • (U+1)) 1) (hK : Size (x • K) b) :
    pricing C (x • symmProd (U+1) K) ≤
      square C K + 3/2*b^2*skew C (qroot C) U := by
  have ha := jordan_upper hc (add_one_star hu) (scale_herm hk x) (inverse_bound hx hX) hK
  have he : symmProd (U+1) (x • K) = x • symmProd (U+1) K := by
    simp only [symmProd,Matrix.mul_smul,Matrix.smul_mul]
    module
  have hf : skew C (qroot C) (U+1) = skew C (qroot C) U := by
    simpa only [shiftScore,one_mul,one_smul] using shifted_skew hc hu 1 1
  rw [he,hf,square_scale,← mul_assoc,← mul_pow,div_mul_cancel₀ _ hx.ne',
    one_pow,one_mul] at ha
  exact ha

theorem higher_split {C U K L : Mat B} (hc : C.PosSemidef)
    (hu : U.IsHermitian) (hk : K.IsHermitian) (hl : L.IsHermitian)
    {x b h t k : ℝ} (hx : 0 < x) (hX : Size (x • (U+1)) 1) (hK : Size (x • K) b)
    (ht : 0 < t) (hh : t < h) (hb : b^2 ≤ k*t) :
    x^2/h*pricing C (symmProd (U+1) K+L) ≤
      square C K/t + 3/2*k*skew C (qroot C) U + x^2/(h-t)*pricing C L := by
  have hj := prod_star (add_one_star hu) hk
  have he := split_price hc (scale_herm hj x) (scale_herm hl x) ht hh
  rw [← smul_add,price_scale,price_scale C L] at he
  have ha := higher_jordan hc hu hk hx hX hK
  have ha' : pricing C (x • symmProd (U+1) K)/t ≤
      square C K/t + 3/2*k*skew C (qroot C) U := by
    rw [div_le_iff₀ ht,add_mul,div_mul_cancel₀ _ ht.ne']
    linarith only [ha,mul_le_mul_of_nonneg_right hb (sk_nonneg hc hu)]
  rw [div_mul_eq_mul_div,show x^2/(h-t)*pricing C L = x^2*pricing C L/(h-t) by ring]
  exact he.trans (add_le_add ha' le_rfl)

end CQC.Cover.Boxes
