import Q733.Response

/-! Nine weight classes for an arbitrary specified physical qubit.
The last definition records the four spin estimates used in ReadWeights. -/

namespace Q733.Binary
noncomputable section
open Matrix Finset
open scoped Matrix
set_option maxHeartbeats 300000
set_option maxRecDepth 2400
attribute [local irreducible] doubles symbols

def sideShadow (V : Frame 3) (S : Finset Label) := shadowSum V S / 3

lemma ordinary_nonnegative (V : Frame 3) (S : Finset Label) :
    0 ≤ ordinary V S := by
  exact div_nonneg (sum_nonneg (s:=S) fun p _ => beta_pos V p) (by norm_num : (0:ℝ) ≤ 3)

lemma sideShadow_nonnegative (V : Frame 3) (S : Finset Label) :
    0 ≤ sideShadow V S := by
  exact div_nonneg (sum_nonneg (s:=S) fun p _ => shadow_pos V p) (by norm_num : (0:ℝ) ≤ 3)

lemma split_simplex {V : Frame 3} (i : Site) (hv : Vᴴ * V = 1)
    (h : ∀ p, 1 ≤ wt p → wt p ≤ 2 → detected V p) :
    5*(ordinary V (offSite i symbols) + ordinary V (onSite i symbols)) +
      ordinary V (offSite i doubles) + ordinary V (onSite i doubles) +
      4*(mean V (spinMap (proj V))/3 + sideShadow V (offSite i symbols) +
        sideShadow V (onSite i symbols)) ≤ 1 := by
  have a (S : Finset Label) :
      ordinary V (offSite i S) + ordinary V (onSite i S) = ordinary V S := by
    rw [ordinary,ordinary,ordinary,← add_div,add_comm]
    exact congrArg (fun x : ℝ => x/3)
      (sum_filter_add_sum_filter_not S (fun p => cell p i = 1) (beta V))
  have b : sideShadow V (offSite i symbols) + sideShadow V (onSite i symbols) =
      mean V (singles (spinMap (proj V)))/3 := by
    rw [sideShadow,sideShadow,← add_div,add_comm,mean_singles]
    exact congrArg (fun x : ℝ => x/3)
      (sum_filter_add_sum_filter_not symbols (fun p => cell p i = 1)
        (fun p => mean V (sand p (spinMap (proj V)))))
  have t := physical_simplex hv h
  rw [shell_first h,shell_second h,beta_single,beta_pair] at t
  norm_num at t
  have s := a symbols
  have d := a doubles
  unfold ordinary at s d
  unfold ordinary
  linarith only [s,d,b,t,shell_pos V 3]

def restAxis (a w : ℕ) : ℂ := 21-4*(w:ℂ)-(3-4*(a:ℂ))
def siteAxis (a _w : ℕ) : ℂ := 3-4*(a:ℂ)
def mixedAxis (a w : ℕ) : ℂ := siteAxis a w * restAxis a w
def restPair (a w : ℕ) : ℂ :=
  ((21-4*(w:ℂ))^2 - (63-8*(w:ℂ)) - 2*mixedAxis a w)/2

lemma lift_character (i : Site) (S : Finset Label) (r : ℕ → ℕ → ℂ)
    (h : ∀ p, ∑ q ∈ S, comm q p = r (cell p i) (wt p)) (p : Label) :
    conjugations S (W p) = r (cell p i) (wt p) • W p :=
  (sum_conjugate S p).trans (congrArg (fun z : ℂ => z • W p) (h p))

attribute [local irreducible] onSite offSite conjugations

lemma char_off (i : Site) (p : Label) :
    ∑ q ∈ offSite i symbols, comm q p = restAxis (cell p i) (wt p) := single_off p i

lemma char_on (i : Site) (p : Label) :
    ∑ q ∈ onSite i symbols, comm q p = siteAxis (cell p i) (wt p) := single_on p i

lemma char_mixed (i : Site) (p : Label) :
    ∑ q ∈ onSite i doubles, comm q p = mixedAxis (cell p i) (wt p) := pair_on p i

lemma char_rest (i : Site) (p : Label) :
    ∑ q ∈ offSite i doubles, comm q p = restPair (cell p i) (wt p) := by
  have e := pair_off p i
  rw [aggregate_eval] at e
  unfold restPair
  refine (eq_div_iff (by norm_num : (2:ℂ) ≠ 0)).mpr ?_
  rw [mul_comm]
  exact e

lemma spin_axis {i : Site} {L : Op →ₗ[ℂ] Op} {r : ℕ → ℕ → ℂ}
    (e : ∀ p, L (W p) = r (cell p i) (wt p) • W p) (p : Label) :
    (L.comp spinMap) (W p) = ((-1:ℂ)^wt p*r (cell p i) (wt p)) • W p := by
  have a : spinMap (W p) = (-1:ℂ)^wt p • W p := reflect_W p
  simp only [LinearMap.comp_apply,a,map_smul,e,smul_smul]

def spinValue (X : Op) (S : Finset Label) :=
  overlapReal X (conjugations S (spinMap X))

def spinEstimates (V : Frame 3) (i : Site) (X : Op) : Prop :=
  let p := mean V (spinMap (proj V))/3
  let t := sideShadow V (offSite i symbols)
  let v := sideShadow V (onSite i symbols)
  let x := overlapReal X (spinMap X)
  let y := spinValue X (offSite i symbols)
  let z := spinValue X (onSite i symbols)
  let l := spinValue X (onSite i doubles)
  (-3*p) ≤ 2*x ∧ 2*x ≤ p ∧ -3*t ≤ 2*y ∧ y ≤ 2*t ∧
  -3*v ≤ 2*z ∧ z ≤ 2*v ∧
  22/100 ≤ 3+ordinary V (offSite i symbols)+ordinary V (offSite i doubles)-2*t+l ∧
  51/100 ≤ 2-ordinary V (offSite i symbols)+2*ordinary V (onSite i symbols)-
      ordinary V (onSite i doubles)-2*t-3*p-3*v-l

end
end Q733.Binary
