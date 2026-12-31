import Cloning.TraceTransfer
import Cloning.Cubic

/-!
# The scalar test at the coefficients used for the cloning bound

We verify the entire interval of trial parameters, starting at the cubic
root. The two free variables in the last comparison stand for the amplitude
in the definition of q and the square root of the compressed input.
The passage to matrices and the computation of the optimal coefficient
are separate arguments in the paper.
-/

namespace Cloning.TraceScalar
noncomputable section
open TraceTransfer

/-- The enclosures and identity shared by the two parameter ranges. -/
def bounds (u γ ν σ : ℝ) : Prop :=
  64546/100000 ≤ u ∧ u ≤ 64548/100000 ∧
  95305/100000 ≤ γ ∧ γ ≤ 95306/100000 ∧
  158712/100000 ≤ ν ∧ ν ≤ 158713/100000 ∧
  (79/50)*σ = ν ∧ 2*γ-2*u = ν/(1+79/50)

theorem location {s : ℝ} (hs : Root s) :
    519704249/100000000 ≤ s ∧ s ≤ 519704250/100000000 := by
  constructor
  · by_contra! h
    have hz := poly_strict (show 5 ≤ s by linarith [hs.lo]) h
    have hh : poly (519704249/100000000) < 0 := by norm_num [poly]
    linarith only [hz,hh,hs.zero]
  by_contra! h
  have hz := poly_strict (show (5:ℝ) ≤ 519704250/100000000 by norm_num) h
  have hh : 0 < poly (519704250/100000000) := by norm_num [poly]
  linarith only [hz,hh,hs.zero]

theorem parameters (s v γ u ν σ : ℝ) (hs : Root s) (hv : v = s/2-1)
    (hg : γ = 4/(s-1)) (hu : u = v-γ) (hn : ν = (1+79/50)*v/(1+v))
    (ht : σ = ν/(79/50)) : bounds u γ ν σ := by
  obtain ⟨h1,h2⟩ := location hs
  have h3 : 0 < s-1 := by linarith only [h1]
  have h4 : 0 < 1+v := by linarith only [h1,hv]
  have g1 : 95305/100000 ≤ γ := by
    rw [hg,le_div_iff₀ h3]
    linarith only [h2]
  have g2 : γ ≤ 95306/100000 := by
    rw [hg,div_le_iff₀ h3]
    linarith only [h1]
  have n1 : 158712/100000 ≤ ν := by
    rw [hn,le_div_iff₀ h4]
    linarith only [h1,hv]
  have n2 : ν ≤ 158713/100000 := by
    rw [hn,div_le_iff₀ h4]
    linarith only [h2,hv]
  refine ⟨by linarith only [h1,hv,hu,g2],by linarith only [h2,hv,hu,g1],
    g1,g2,n1,n2,by linarith only [ht],?_⟩
  have h5 : 0 < s := by linarith only [h1]
  have eq := normalization s (by linarith only [h1]) hs.zero
  have rat : ν/(1+79/50) = 1-2/s := by
    rw [hn,hv]
    have hp : 1+(s/2-1) = s/2 := by ring
    rw [hp]
    field_simp
    ring
  rw [rat]
  linarith only [eq,hg,hv,hu]

theorem cap (u γ ν σ x y : ℝ) (h : bounds u γ ν σ)
    (hx : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    2*γ*x*y-u*x^2-u*y^2 ≤ ν*y^2/(1+79/50*y^2) := by
  obtain ⟨u1,u2,g1,g2,n1,n2,_,id⟩ := h
  have hu : 0 < u := by linarith only [u1]
  have hg : 0 < γ := by linarith only [g1]
  refine boundedQuadratic u γ ν (79/50) x y hu hg (by norm_num)
    (by linarith only [n1]) hx hy hy' id ?_ ?_ ?_
  · rw [div_le_iff₀ (by norm_num : (0:ℝ)<1+79/50)]
    linarith only [n2,u1]
  · rw [div_le_iff₀ (by norm_num : (0:ℝ)<(1+79/50)^2)]
    linarith only [n2,u2,g1]
  have hy1 : u/γ ≤ 678/1000 := by
    rw [div_le_iff₀ hg]
    linarith only [u2,g1]
  have hy2 := pow_le_pow_left₀ (div_nonneg hu.le hg.le) hy1 2
  have hx2 := pow_le_pow_left₀ hg.le g2 2
  refine le_trans (b := 763/1000) ?_ ?_
  · rw [sub_le_iff_le_add,div_le_iff₀ hu]
    linarith only [u1,hx2,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 64546/100000) u1 2]
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 1+79/50*(u/γ)^2)]
  linarith only [hy2,n1]

/-- Estimate the small-parameter slope by an absolute rational bound. -/
theorem slope (u γ ν σ x j a z : ℝ) (h : bounds u γ ν σ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hz : 0 < z) (hz' : z ≤ 1/2)
    (eq : j = 1/(211/1000+ν*z^2))
    (sq : a^2 = (975/1000)*(211/1000)*(1+(211/1000)/(ν*z^2))) :
    (γ*x/(1+(u-211/1000)*j))^2 ≤ a^2 := by
  obtain ⟨u1,_,g1,g2,n1,n2,_,_⟩ := h
  have hn : 0 < ν := by linarith only [n1]
  have hp : ν*z^2 ≤ 158713/400000 := by
    have hc := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le hz' 2) hn.le
    linarith only [hc,n2]
  have hj : 1645/1000 ≤ j := by
    rw [eq,le_div_iff₀ (by positivity : (0:ℝ) < 211/1000+ν*z^2)]
    linarith only [hp]
  have hv : 17143/10000 ≤ 1+(u-211/1000)*j := by
    have k := mul_nonneg (sub_nonneg.mpr u1) (sub_nonneg.mpr hj)
    linarith only [u1,hj,k]
  have hq : 0 < 1+(u-211/1000)*j := by linarith only [hv]
  have hg : 0 < γ := by linarith only [g1]
  have hi : γ*x/(1+(u-211/1000)*j) ≤ 556/1000 := by
    rw [div_le_iff₀ hq]
    linarith only [hv,g2,mul_le_mul_of_nonneg_left hx' hg.le]
  have hmin : 53/100 ≤ (211/1000)/(ν*z^2) := by
    rw [le_div_iff₀ (by positivity : 0 < ν*z^2)]
    linarith only [hp]
  have hl := pow_le_pow_left₀ (div_nonneg (mul_nonneg hg.le hx) hq.le) hi 2
  linarith only [hl,sq,hmin]

theorem small (u γ ν σ x y j k a z : ℝ) (h : bounds u γ ν σ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy' : y ≤ 1)
    (hz : 0 < z) (hz' : z ≤ 1/2) (hjk : j ≤ k)
    (eq : j = 1/(211/1000+ν*z^2))
    (sq : a^2 = (975/1000)*(211/1000)*(1+(211/1000)/(ν*z^2))) :
    2*γ*x*y-u*x^2-(u-211/1000)*y^2-y^2/k ≤ σ*(1-z)^2+a^2*(k-j) := by
  obtain ⟨u1,_,g1,_,n1,_,hs,_⟩ := (show bounds u γ ν σ from h)
  have hn : 0 < ν := by linarith only [n1]
  have hg : 0 ≤ γ := by linarith only [g1]
  have hj : 0 < j := by rw [eq]; positivity
  have hb : 0 < u-211/1000 := by linarith only [u1]
  have sl := slope u γ ν σ x j a z h hx hx' hz hz' eq sq
  have base : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      2*(γ*x)*t-(u-211/1000)*t^2-t^2/j ≤ σ*(1-z)^2+u*x^2 := by
    intro t ht ht'
    have hσ : 0 ≤ σ := by linarith only [hs,n1]
    have hd := scalarTrial (79/50) σ (t^2) z (by norm_num) hσ (sq_nonneg t)
    rw [mul_comm σ (79/50),hs] at hd
    rw [eq,div_div_eq_mul_div,div_one]
    linarith only [hd,cap u γ ν σ x t h hx' ht ht']
  have hi := smallParameter y (γ*x) (u-211/1000) j k (a^2)
    (σ*(1-z)^2+u*x^2) hy' (mul_nonneg hg hx) hb hj hjk sl base
  linarith only [hi]

/-- A lower affine bound for the square root in the large-parameter test. -/
theorem support (ν z a b e : ℝ) (hn : 0 < ν) (hn' : ν ≤ 158713/100000)
    (hz : 0 < z) (ha : 0 ≤ a)
    (sq : a^2 = (975/1000)*(211/1000)*(1+(211/1000)/(ν*z^2)))
    (hs : b^2+e^2*(158713/100000)/(211/1000) < (975/1000)*(211/1000)) :
    b*z+e ≤ a*z := by
  have ht : 0 < (211/1000)/ν := by positivity
  have h1 : b^2+e^2/((211/1000)/ν) ≤ (975/1000)*(211/1000) := by
    rw [div_div_eq_mul_div]
    linarith only [hs,mul_le_mul_of_nonneg_left hn' (sq_nonneg e)]
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ z^2+(211/1000)/ν by positivity)
  have h3 := affineSupport z b e _ ht
  have h4 : (a*z)^2 = (975/1000)*(211/1000)*(z^2+(211/1000)/ν) := by
    rw [mul_pow,sq]
    field_simp
    ring
  have h5 : 0 ≤ (b*((211/1000)/ν)-e*z)^2/((211/1000)/ν) := by positivity
  by_contra! h
  have h6 := pow_lt_pow_left₀ h (mul_nonneg ha hz.le) (by decide : (2:ℕ) ≠ 0)
  linarith only [h2,h3,h4,h5,h6]

theorem comparison (u γ ν σ j a z : ℝ) (h : bounds u γ ν σ)
    (hz : 1/2 ≤ z) (hz' : z ≤ 1) (ha : 0 ≤ a)
    (eq : j = 1/(211/1000+ν*z^2))
    (sq : a^2 = (975/1000)*(211/1000)*(1+(211/1000)/(ν*z^2))) :
    (γ-a)^2/(u-211/1000)-u ≤ σ*(1-z)^2-a^2*j := by
  obtain ⟨u1,_,g1,g2,n1,n2,hs,_⟩ := h
  have hn : 0 < ν := by linarith only [n1]
  have hp : 0 < z := by linarith only [hz]
  have hb : 0 < u-211/1000 := by linarith only [u1]
  have hz2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hz 2
  have hc : (211/1000)/(ν*z^2) ≤ 54/100 := by
    rw [div_le_iff₀ (by positivity : 0 < ν*z^2)]
    linarith only [mul_le_mul_of_nonneg_left hz2 hn.le,n1]
  have ag : a ≤ γ := by
    by_contra! hg
    have he := pow_lt_pow_left₀ (g1.trans_lt hg) (by norm_num) (by decide : (2:ℕ) ≠ 0)
    linarith only [sq,hc,he]
  have cont : ∃ b e : ℝ, b*z+e ≤ a*z ∧ 8/100000 ≤ lower b e z := by
    rcases largeRange z hz hz' with ⟨_,low⟩|⟨_,low⟩
    · exact ⟨_,_,support ν z a _ _ hn n2 hp ha sq supportConstants.1,low⟩
    exact ⟨_,_,support ν z a _ _ hn n2 hp ha sq supportConstants.2,low⟩
  obtain ⟨b,e,hbe,low⟩ := cont
  have hg : (γ-a)*z ≤ (95306/100000-b)*z-e := by
    linarith only [mul_le_mul_of_nonneg_right g2 hp.le,hbe]
  have hg2 := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr ag) hp.le) hg 2
  have a1 : a^2*j*z^2 = (975/1000)*(211/1000)/ν := by
    have hden : 0 < 211/1000+ν*z^2 := by positivity
    rw [sq,eq]
    field_simp
    ring
  have a2 : (975/1000)*(211/1000)/ν ≤ (975/1000)*(211/1000)/(158712/100000) := by
    rw [div_le_div_iff₀ hn (by norm_num)]
    linarith only [n1]
  have ht : 10045/10000 ≤ σ := by linarith only [hs,n1]
  let q := 10045/10000*z^2*(1-z)^2+64546/100000*z^2-
            (975/1000)*(211/1000)/(158712/100000)
  have hq : 0 ≤ q := by
    dsimp only [q]
    norm_num
    linarith only [hz2,mul_nonneg (sq_nonneg z) (sq_nonneg (1-z))]
  have hq' : q ≤ (σ*(1-z)^2-a^2*j+u)*z^2 := by
    dsimp only [q]
    linarith only [mul_le_mul_of_nonneg_right ht
      (mul_nonneg (sq_nonneg z) (sq_nonneg (1-z))),
      mul_le_mul_of_nonneg_right u1 (sq_nonneg z),a1,a2]
  have hi := mul_le_mul (sub_le_sub u1 (le_refl (211/1000))) hq' hq hb.le
  rw [sub_le_iff_le_add,div_le_iff₀ hb]
  apply le_of_mul_le_mul_right _ (show 0 < z^2 by positivity)
  dsimp only [q] at hi
  unfold lower at low
  norm_num at hi low
  linarith only [low,hi,hg2]

/-- Complete the test for every value of the two scalar decision variables. -/
theorem allTrials (u γ ν σ x y j k a z : ℝ) (h : bounds u γ ν σ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy' : y ≤ 1)
    (hz : 0 < z) (hz' : z ≤ 1) (hjk : j ≤ k) (ha : 0 ≤ a)
    (eq : j = 1/(211/1000+ν*z^2))
    (sq : a^2 = (975/1000)*(211/1000)*(1+(211/1000)/(ν*z^2))) :
    2*γ*x*y-u*x^2-(u-211/1000)*y^2-y^2/k ≤ σ*(1-z)^2+a^2*(k-j) := by
  rcases le_total z (1/2) with hz0|hz0
  · exact small u γ ν σ x y j k a z h hx hx' hy' hz hz0 hjk eq sq
  have cmp := comparison u γ ν σ j a z h hz0 hz' ha eq sq
  obtain ⟨u1,_,_,_,n1,_,hs,_⟩ := h
  have hn : 0 < ν := by linarith only [n1]
  have ht : 0 ≤ σ := by linarith only [hs,n1]
  have hj : 0 < j := by rw [eq]; positivity
  have hb : 0 < u-211/1000 := by linarith only [u1]
  have hp : 0 ≤ σ*(1-z)^2-a^2*j+a^2*k := by
    linarith only [mul_nonneg ht (sq_nonneg (1-z)),
      mul_le_mul_of_nonneg_left hjk (sq_nonneg a)]
  have step := largeParameter u γ a (u-211/1000) x y k (σ*(1-z)^2-a^2*j)
    (hj.trans_le hjk) hb hx hx' cmp hp
  linarith only [step]

/-- The scalar inequality of the plane test at w=0.211 and λ=0.975.
Take the supremum over x in [0,1] and y in [0,1] to recover g(k). -/
theorem planeTest (s v γ u ν σ z ρ x y : ℝ) (hs : Root s) (hv : v = s/2-1)
    (hg : γ = 4/(s-1)) (hu : u = v-γ) (hn : ν = (1+79/50)*v/(1+v))
    (ht : σ = ν/(79/50)) (hz : 0 < z) (hz' : z ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (_hy : 0 ≤ y) (hy' : y ≤ 1)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1000/211-1/(211/1000+ν*z^2)) :
    2*γ*x*y-u*x^2-u*y^2-(1/(1000/211-ρ)-211/1000)*y^2 ≤
      (975/1000)*(1-ρ/(1000/211-1/(211/1000+ν*z^2)))+σ*(1-z)^2 := by
  have h := parameters s v γ u ν σ hs hv hg hu hn ht
  have n1 := h.2.2.2.2.1
  have hp : 0 < ν := by linarith only [n1]
  let j := 1/(211/1000+ν*z^2)
  let k := 1000/211-ρ
  have hjk : j ≤ k := by dsimp only [j,k]; linarith only [hr']
  have hgk : k ≤ 1000/211 := by dsimp only [k]; linarith only [hr]
  have hd : 0 < 1000/211-j := by
    dsimp only [j]
    rw [sub_pos,div_lt_iff₀ (by positivity : 0 < 211/1000+ν*z^2)]
    linarith only [show 0 < ν*z^2 by positivity]
  let a := Real.sqrt ((975/1000)*(211/1000)*(1+(211/1000)/(ν*z^2)))
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have sq : a^2=(975/1000)*(211/1000)*(1+(211/1000)/(ν*z^2)) := by
    exact Real.sq_sqrt (by positivity)
  have rel : a^2*(1000/211-j) = 975/1000 := by
    have hp' : 0 < 211/1000+ν*z^2 := by positivity
    rw [sq]
    dsimp only [j]
    field_simp
    ring
  have val : a^2*(k-j) = 975/1000*(1-ρ/(1000/211-j)) := by
    have eq : 1-ρ/(1000/211-j) = (k-j)/(1000/211-j) := by
      rw [eq_div_iff hd.ne',sub_mul,div_mul_cancel₀ _ hd.ne']
      dsimp only [k]
      ring
    rw [eq,← mul_div_assoc,eq_div_iff hd.ne']
    linarith only [congrArg (fun t : ℝ => t*(k-j)) rel]
  have main := allTrials u γ ν σ x y j k a z h hx hx' hy' hz hz' hjk ha rfl sq
  rw [val] at main
  have div : 1/k*y^2 = y^2/k := by ring
  change 2*γ*x*y-u*x^2-u*y^2-(1/k-211/1000)*y^2 ≤
    (975/1000)*(1-ρ/(1000/211-j))+σ*(1-z)^2
  linarith only [main,div,hgk]

/-- Last arithmetic step of the second rounding estimate. -/
theorem cubeRoot (e q : ℝ) (hq : 0 < q) (he : e ≤ 1)
    (h : 36*q ≤ 1 → e^2 ≤ 370000*q^3/(36*q)+4*(36*q)^2) :
    e ≤ 128*q := by
  by_cases hp : 36*q ≤ 1
  · have h1 := h hp
    have h2 : 370000*q^3/(36*q) = 370000/36*q^2 := by
      field_simp
      ring
    rw [h2] at h1
    by_contra! hn
    have h3 := pow_lt_pow_left₀ hn (by positivity) (by decide : (2:ℕ) ≠ 0)
    linarith only [h1,h3,sq_nonneg q]
  linarith only [hp,he,hq]

section Effects

/-- A single tangent line covers the full optimization defining the cap. -/
theorem tangent (u γ k a y : ℝ) (hu : 0 < u+k)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hk : 0 ≤ γ^2/(u+k)-u) :
    2*γ*a*y-u*a^2-u*y^2 ≤ γ^2/(u+k)-u+k*y^2 := by
  have hs := auxiliarySquare (u+k) γ y a hu
  have hi : 0 ≤ ((u+k)*y-γ*a)^2/(u+k) := by positivity
  have hm := mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha ha' 2)) hk
  rw [show γ^2*a^2/(u+k)=a^2*(γ^2/(u+k)) by ring] at hs
  linarith only [hi,hs,hm]

/-- Interpolate a determinant in the norm d of a rank-one effect. -/
theorem interpolate (a b c e p g : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : a ≤ b) (hc : e ≤ c) (hl : g ≤ a*c) (hr : g ≤ b*e) :
    g ≤ ((1-p)*a+p*b)*((1-p)*c+p*e) := by
  have h0 := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp'))
    (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hc))
  linarith only [h0,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hp'),
    mul_le_mul_of_nonneg_left hr hp]

/-- In a basis starting with the axis of S, the effect has diagonal
z, d-z and off-diagonal entry b. The projection P has unit axis (x,y). -/
theorem planeDet (z d b x y H l A C : ℝ)
    (hb : b^2=z*(d-z)) (hxy : x^2+y^2=1)
    (eq : C=A+l-H*d) (hp : 0 ≤ A+C) (det : l*H*z ≤ A*C) :
    H*(z*x^2+2*b*x*y+(d-z)*y^2)-l*y^2 ≤ A := by
  let r := H*(2*z-d)+l
  let t := 2*H*b
  have h0 : r^2+t^2 ≤ (A+C)^2 := by
    subst C
    dsimp only [r,t]
    linarith only [det,congrArg (fun q : ℝ => H^2*q) hb]
  have h1 : (r*(x^2-y^2)+t*(2*x*y))^2 ≤ r^2+t^2 := by
    have hs : (x^2-y^2)^2+(2*x*y)^2=1 := by
      linarith only [congrArg (fun q : ℝ => q^2) hxy]
    have hd : (r*(x^2-y^2)+t*(2*x*y))^2+(r*(2*x*y)-t*(x^2-y^2))^2 =
        (r^2+t^2)*((x^2-y^2)^2+(2*x*y)^2) := by ring
    rw [hs,mul_one] at hd
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) hd.le
  have h2 : r*(x^2-y^2)+t*(2*x*y) ≤ A+C := by
    by_contra! h
    have hf := pow_lt_pow_left₀ h hp (by decide : (2:ℕ) ≠ 0)
    exact (not_lt.mpr (h1.trans h0)) hf
  dsimp only [r,t] at h2
  linarith only [h2,eq,congrArg (fun q : ℝ => (H*d-l)*q) hxy]

/-- Pay for the increase after compression from the rational-function margin. -/
theorem compression (m f b e z : ℝ) (hf : m^2 ≤ (79/10)*f)
    (hu : m ≤ 7/5) (hz : z^2=b*(1-b)) :
    m*(2*z*e+e^2) ≤ f*b*(1-b)+(93/10)*e^2 := by
  have h0 := mul_le_mul_of_nonneg_right hf (sq_nonneg z)
  have h1 := mul_le_mul_of_nonneg_right hu (sq_nonneg e)
  have h2 := sq_nonneg (m*z-(79/10)*e)
  rw [mul_assoc f b,← hz]
  linarith only [h0,h1,h2]

end Effects

end
end Cloning.TraceScalar
