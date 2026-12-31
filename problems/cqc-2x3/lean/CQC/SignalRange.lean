import CQC.SignalSigns
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Order.IntermediateValue

/-! Joint convexity, reflection symmetry and continuity imply the
interval formula on the rectangle of unobserved coordinates. The
physical hypotheses of this scalar reduction are explicit. -/
noncomputable section
namespace CQC.TwoSignals
open Set
set_option maxHeartbeats 3600000

def rectangle (u v : ℝ) : Set (ℝ × ℝ) :=
  {w | |w.1| ≤ u ∧ |w.2| ≤ v}

theorem interpolate {y u : ℝ} (h : |y| ≤ u) :
    ∃ t ∈ Icc (0:ℝ) 1, (1-t)*(-u)+t*u = y := by
  have hu := (abs_nonneg y).trans h
  rcases hu.eq_or_lt with a|a
  · rw [← a] at h ⊢
    exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [abs_nonpos_iff.mp h]⟩
  have ha := abs_le.mp h
  have h2 : 0 < 2*u := by positivity
  refine ⟨(y+u)/(2*u),⟨div_nonneg (by linarith only [ha.1]) h2.le,
    (div_le_one h2).mpr (by linarith only [ha.2])⟩,?_⟩
  field_simp
  ring

variable {F : ℝ × ℝ → ℝ} {u v : ℝ}

theorem reflected_minimum (hc : ConvexOn ℝ (rectangle u v) F)
    (flip : ∀ a b, F (-a,-b) = F (a,b)) {y z : ℝ} (hy : |y| ≤ u) (hz : |z| ≤ v) :
    F (0,0) ≤ F (y,z) := by
  have hm : (-y,-z) ∈ rectangle u v := ⟨by simpa using hy,by simpa using hz⟩
  have e : (1/2:ℝ) • (y,z) + (1/2:ℝ) • (-y,-z) = (0,0) := by
    ext <;> simp
  have h := hc.2 (show (y,z) ∈ rectangle u v from ⟨hy,hz⟩) hm
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  rw [e,flip] at h
  simp only [smul_eq_mul] at h
  linarith only [h]

theorem corner_bound (hc : ConvexOn ℝ (rectangle u v) F) {M : ℝ}
    (corner : ∀ a b, |a| = u → |b| = v → F (a,b) ≤ M)
    {y z : ℝ} (hy : |y| ≤ u) (hz : |z| ≤ v) : F (y,z) ≤ M := by
  have hu := (abs_nonneg y).trans hy
  have hv := (abs_nonneg z).trans hz
  have cap {a b w : ℝ × ℝ} {t : ℝ}
      (ha : a ∈ rectangle u v) (hb : b ∈ rectangle u v)
      (hta : F a ≤ M) (htb : F b ≤ M)
      (ht : t ∈ Icc (0:ℝ) 1) (e : (1-t) • a + t • b = w) : F w ≤ M := by
    have k := hc.2 ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    rw [e,smul_eq_mul,smul_eq_mul] at k
    linarith only [k,mul_le_mul_of_nonneg_left hta (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left htb ht.1]
  have edge (a : ℝ) (ha : |a| = u) : F (a,z) ≤ M := by
    obtain ⟨t,ht,e⟩ := interpolate hz
    have l : |(-v)| = v := by rw [abs_neg,abs_of_nonneg hv]
    have r := abs_of_nonneg hv
    refine cap (a := (a,-v)) (b := (a,v)) ⟨ha.le,l.le⟩ ⟨ha.le,r.le⟩
      (corner _ _ ha l) (corner _ _ ha r) ht ?_
    apply Prod.ext
    · change (1-t)*a+t*a = a
      ring
    · exact e
  obtain ⟨t,ht,e⟩ := interpolate hy
  have l : |(-u)| = u := by rw [abs_neg,abs_of_nonneg hu]
  have r := abs_of_nonneg hu
  refine cap (a := (-u,z)) (b := (u,z)) ⟨l.le,hz⟩ ⟨r.le,hz⟩
    (edge _ l) (edge _ r) ht ?_
  apply Prod.ext
  · exact e
  · change (1-t)*z+t*z = z
    ring

theorem image_interval (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc : ConvexOn ℝ (rectangle u v) F) (hf : ContinuousOn F (rectangle u v))
    (flip : ∀ a b, F (-a,-b) = F (a,b)) (top : F (u,v) ≤ F (u,-v)) :
    F '' rectangle u v = Icc (F (0,0)) (F (u,-v)) := by
  have corners (a b : ℝ) (ha : |a| = u) (hb : |b| = v) : F (a,b) ≤ F (u,-v) := by
    have l : a = u ∨ a = -u := (abs_eq hu).mp ha
    have r : b = v ∨ b = -v := (abs_eq hv).mp hb
    rcases l with ha|ha <;> rcases r with hb|hb <;> rw [ha,hb]
    · exact top
    · simpa using (flip u (-v)).le
    · exact (flip u v).le.trans top
  apply Subset.antisymm
  · rintro _ ⟨⟨y,z⟩,⟨hy,hz⟩,rfl⟩
    exact ⟨reflected_minimum hc flip hy hz,corner_bound hc corners hy hz⟩
  have h₀ : (0,0) ∈ rectangle u v := ⟨by simpa using hu,by simpa using hv⟩
  have h₁ : (u,-v) ∈ rectangle u v :=
    ⟨(abs_of_nonneg hu).le,by simp [abs_of_nonneg hv]⟩
  exact hc.1.isPreconnected.intermediate_value h₀ h₁ hf

theorem phase_range {a b c d p measured : ℝ}
    (hp : 0 < p) (hp' : p < 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : a^2+b^2+u^2 = 1) (hs : c^2+d^2+v^2 = 1)
    (hc : ConvexOn ℝ (rectangle u v) F) (hf : ContinuousOn F (rectangle u v))
    (flip : ∀ y z, F (-y,-z) = F (y,z))
    (left : F (u,-v) = information p (overlap a b c d u (-v)) - measured)
    (right : F (u,v) = information p (overlap a b c d u v) - measured) :
    F '' rectangle u v = Icc (F (0,0)) (F (u,-v)) ∧
    constant*p*(1-p)*(u*v) ≤ F (u,-v) - F (u,v) := by
  have h := contrast hp hp' hu hv ht hs
  have e : F (u,v) ≤ F (u,-v) := by
    rw [left,right]
    exact sub_le_sub (sign_order hp hp' hu hv ht hs) le_rfl
  refine ⟨image_interval hu hv hc hf flip e,?_⟩
  rw [left,right]
  linarith only [h]

end CQC.TwoSignals
#print axioms CQC.TwoSignals.interpolate
#print axioms CQC.TwoSignals.reflected_minimum
#print axioms CQC.TwoSignals.corner_bound
#print axioms CQC.TwoSignals.image_interval
#print axioms CQC.TwoSignals.phase_range
