import Cloning.Extended

/-!
# Testing an ordinary Gram factor on translated rows

The real Hilbert space statements give the supporting form and its
coefficients. The scalar comparison allows eigenvector equations at a
fixed trial value. The integer expansion is checked separately.
-/

namespace Cloning.Projection
noncomputable section
open scoped RealInnerProductSpace

section Rows
variable {I J K E : Type*} [Fintype I] [Fintype J] [Fintype K]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def rows (T : I → J → ℝ) (A : J → E) (i : I) : E :=
  ∑ a, T i a • A a

def pair (M : I → I → ℝ) (X Y : I → E) : ℝ :=
  ∑ i, ∑ j, M i j * ⟪X i, Y j⟫

def mul (M : I → I → ℝ) (T : I → J → ℝ) (i : I) (a : J) : ℝ :=
  ∑ j, M i j * T j a

def penalty (M : I → I → ℝ) (T : I → J → ℝ) (a b : J) : ℝ :=
  ∑ i, T i a * mul M T i b

def gram (F : I → K → ℝ) (i j : I) : ℝ :=
  ∑ k, F i k * F j k

theorem symmetric (M : I → I → ℝ) (h : ∀ i j, M i j = M j i) (X Y : I → E) :
    pair M X Y = pair M Y X := by
  unfold pair
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [h i j, real_inner_comm (X i)]

theorem translate (M : I → I → ℝ) (X Y : I → E) :
    pair M (fun i => X i - Y i) (fun i => X i - Y i) =
      pair M X X - pair M X Y - (pair M Y X - pair M Y Y) := by
  simp only [pair, inner_sub_left, inner_sub_right, mul_sub, Finset.sum_sub_distrib]
  ring

theorem supporting [FiniteDimensional ℝ E] (M : I → I → ℝ)
    (hs : ∀ i j, M i j = M j i) (hp : ∀ x, 0 ≤ Diagonal.form M x) (X Y : I → E) :
    2*pair M X Y - pair M Y Y ≤ pair M X X := by
  have h : 0 ≤ pair M (fun i => X i - Y i) (fun i => X i - Y i) :=
    Diagonal.vectorTest M hp _
  rw [translate, symmetric M hs Y X] at h
  linarith only [h]

theorem cross_expansion (M : I → I → ℝ) (T : I → J → ℝ) (X : I → E) (A : J → E) :
    pair M X (rows T A) = ∑ i, ∑ a, mul M T i a * ⟪X i, A a⟫ := by
  unfold pair rows mul
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [inner_sum, real_inner_smul_right, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem penalty_expansion (M : I → I → ℝ) (T : I → J → ℝ) (A : J → E) :
    pair M (rows T A) (rows T A) = pair (penalty M T) A A := by
  rw [cross_expansion]
  unfold rows pair penalty
  simp only [sum_inner, real_inner_smul_left, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem gram_expansion (F : I → K → ℝ) (X : I → E) :
    pair (gram F) X X = ∑ k, ‖∑ i, F i k • X i‖^2 := by
  unfold pair gram
  simp only [Finset.sum_mul, ← real_inner_self_eq_norm_sq, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm (X i) (X j)]
  ring

theorem gram_nonneg (F : I → K → ℝ) (X : I → E) : 0 ≤ pair (gram F) X X := by
  rw [gram_expansion]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype J] in
theorem gram_mul (F : I → K → ℝ) (T : I → J → ℝ) (i : I) (a : J) :
    mul (gram F) T i a = ∑ k, F i k * ∑ j, F j k * T j a := by
  simp only [mul, gram, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

variable [DecidableEq I]
def net (F : I → K → ℝ) (d : I → ℝ) (i j : I) : ℝ :=
  gram F i j - if i = j then d i else 0

omit [Fintype J] in
theorem net_mul (F : I → K → ℝ) (d : I → ℝ) (T : I → J → ℝ) (i : I) (a : J) :
    mul (net F d) T i a =
      (∑ k, F i k * ∑ j, F j k * T j a) - d i * T i a := by
  rw [← gram_mul]
  simp [mul, net, sub_mul, Finset.sum_sub_distrib, ite_mul]

theorem net_pair (F : I → K → ℝ) (d : I → ℝ) (X : I → E) :
    pair (net F d) X X = pair (gram F) X X - ∑ i, d i * ‖X i‖^2 := by
  simp [pair, net, sub_mul, Finset.sum_sub_distrib, ite_mul, real_inner_self_eq_norm_sq]

omit [Fintype I] in
theorem net_symm (F : I → K → ℝ) (d : I → ℝ) (i j : I) : net F d i j = net F d j i := by
  by_cases h : i = j
  · rw [h]
  simp only [net, h, Ne.symm h, ↓reduceIte, sub_zero, gram]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem block [FiniteDimensional ℝ E] (F : I → K → ℝ) (d : I → ℝ)
    (hp : ∀ x, 0 ≤ Diagonal.form (net F d) x) (X : I → E)
    (T : I → J → ℝ) (A : J → E) (C : J → J → ℝ) :
    (∑ i, d i * ‖X i‖^2) +
        2*(∑ i, ∑ a, mul (net F d) T i a * ⟪X i, A a⟫) -
        pair (penalty (net F d) T) A A - pair (gram C) A A ≤
      ∑ k, ‖∑ i, F i k • X i‖^2 := by
  have h := supporting (net F d) (net_symm F d) hp X (rows T A)
  rw [net_pair F d X, penalty_expansion, cross_expansion] at h
  rw [← gram_expansion]
  linarith only [h, gram_nonneg C A]

end Rows

section Transfer
variable {I : Type*} [Fintype I]

theorem abs_sum (c m : I → ℝ) {r : ℝ} (h : ∀ i, |m i| ≤ r) :
    |∑ i, c i * m i| ≤ (∑ i, |c i|)*r := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem trial (p q : ℝ) (c m f : I → ℝ) (h : ∀ i, f i = p*m i) :
    ∑ i, c i*(f i-q*m i) = (p-q) * ∑ i, c i*m i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h i]
  ring

theorem one_pivot (a : ℝ) (v m : I → ℝ) (u : I)
    (h : m u = ∑ i, v i*m i) (c : I → ℝ) :
    a*m u + ∑ i, c i*m i = ∑ i, (c i+a*v i)*m i := by
  rw [h, Finset.mul_sum, add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem endpoint (x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : a+b=1/2) :
    x*a+y*b ≤ max x y/2 := by
  calc
    _ ≤ max x y * a + max x y * b :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hb)
    _ = _ := by
      rw [← mul_add, hm]
      ring

theorem compare {p q B D A T Q R L : ℝ}
    (hq : q ≤ B) (hA : 0 ≤ A) (ht : A ≤ T) (hL : 4*T+L ≤ D)
    (hQ : (B-p)*A ≤ Q) (hR : R < q*D)
    (h : p*D + 4*Q ≤ R + (p-q)*L ∨ p < q) :
    p < q := by
  by_contra! hn
  have hx := h.resolve_right (not_lt.mpr hn)
  have h₁ := mul_nonneg (sub_nonneg.mpr hq) hA
  have h₂ := mul_nonneg (sub_nonneg.mpr hn)
    (sub_nonneg.mpr (show 4*A+L ≤ D by linarith only [ht,hL]))
  linarith only [hx,hQ,hR,h₁,h₂]

theorem projected {p q B D A T Q x y a b R L : ℝ}
    (u v m : I → ℝ) (h : ∀ i, |m i| ≤ 9/32)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : a+b=1/2)
    (hu : ∑ i, |u i| ≤ R) (hv : ∑ i, |v i| ≤ L)
    (hq : q ≤ B) (hA : 0 ≤ A) (ht : A ≤ T)
    (hL : 4*T+L*(9/32) ≤ D) (hQ : (B-p)*A ≤ Q)
    (hR : max x y/2 + R*(9/32) < q*D)
    (hx : p*D+4*Q ≤ x*a+y*b+(∑ i, u i*m i)+(p-q)*(∑ i, v i*m i)) :
    p < q := by
  apply compare (R := max x y/2 + R*(9/32)) hq hA ht hL hQ hR
  by_cases hn : p < q
  · exact Or.inr hn
  left
  have h₁ := (le_abs_self _).trans ((abs_sum u m h).trans
    (mul_le_mul_of_nonneg_right hu (by norm_num)))
  have h₂ := (le_abs_self _).trans ((abs_sum v m h).trans
    (mul_le_mul_of_nonneg_right hv (by norm_num)))
  exact hx.trans (add_le_add (add_le_add (endpoint x y a b ha hb hm) h₁)
    (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr (le_of_not_gt hn))))

theorem signed_decomposition {A B C D U V W S Q p : ℝ}
    (heq : p*D+4*S+4*Q = W)
    (hpart : A+B-C ≤ 4*S)
    (hz : W-A-B+C = U+V) :
    p*D+4*Q ≤ U+V := by
  linarith only [heq,hpart,hz]

theorem assigned_mass {a b e m u p : ℝ} (he : (p-1)*a = 2*u+e)
    (hm : (p-1)*b = 2*u+m) (q x y : ℝ) :
    x*((q-1)*a-2*u-e)+y*((q-1)*b-2*u-m) = (p-q)*(-x*a-y*b) := by
  rw [show (q-1)*a-2*u-e = (q-p)*a by linarith only [he],
      show (q-1)*b-2*u-m = (q-p)*b by linarith only [hm]]
  ring

theorem packed_inner (c : I → ℝ) {J : Type*} [Fintype J]
    (t : I → J → ℝ) (w : J → ℝ) :
    ∑ i, c i * ∑ j, t i j * w j = ∑ j, (∑ i, c i * t i j) * w j := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

end Transfer

section Classes

/-- Two diagonal coefficients, followed by five sums of absolute values. -/
structure Five where
  d₀ : ℝ
  d₁ : ℝ
  aa : ℝ
  ab : ℝ
  ae : ℝ
  bb : ℝ
  bm : ℝ

def charge (f : Five) (a b : ℝ) : ℝ :=
  f.aa*a + f.ab*((a+b)/4) + f.ae*(a/4) + f.bb*b + f.bm*(b/2)

def leftPrice (f : Five) : ℝ := f.d₀ + f.aa + (f.ae+f.ab)/4
def rightPrice (f : Five) : ℝ := f.d₁ + f.bb + f.bm/2 + f.ab/4
def price (f : Five) : ℝ :=
  max (7*leftPrice f + 9*rightPrice f) (8*leftPrice f + 8*rightPrice f) / 32

theorem band {a b : ℝ} (ha : 7/32 ≤ a) (hab : a ≤ b) (hm : a+b = 1/2)
    (x y : ℝ) :
    x*a+y*b ≤ max (7*x+9*y) (8*x+8*y)/32 := by
  rcases le_total x y with h | h
  · have h₁ := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ha)
    have h₂ := le_max_left (7*x+9*y) (8*x+8*y)
    linarith only [h₁, h₂, congrArg (fun t => y*t) hm]
  · have h₀ : a ≤ 1/4 := by linarith only [hab, hm]
    have h₁ := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h₀)
    have h₂ := le_max_right (7*x+9*y) (8*x+8*y)
    linarith only [h₁, h₂, congrArg (fun t => y*t) hm]

theorem byClasses (f : Five) {a b r : ℝ}
    (ha : 7/32 ≤ a) (hab : a ≤ b) (hm : a+b = 1/2)
    (hr : r ≤ charge f a b) :
    f.d₀*a+f.d₁*b+r ≤ price f := by
  apply le_trans _ (band ha hab hm (leftPrice f) (rightPrice f))
  unfold leftPrice rightPrice
  unfold charge at hr
  linarith only [hr]

theorem fiveSums {I : Type*} [Fintype I]
    (c m : Fin 5 → I → ℝ) (d l : Fin 5 → ℝ)
    (hm : ∀ j i, |m j i| ≤ d j) (hd : ∀ j, 0 ≤ d j)
    (hc : ∀ j, ∑ i, |c j i| ≤ l j) :
    ∑ j, ∑ i, c j i * m j i ≤ ∑ j, l j * d j := by
  refine Finset.sum_le_sum fun j _ => ?_
  exact (le_abs_self _).trans ((abs_sum (c j) (m j) (hm j)).trans
    (mul_le_mul_of_nonneg_right (hc j) (hd j)))

def trialValue : ℝ := 22995589536/10^10
def inputLimit : ℝ := 38587276798409686860636160000
def slopeLimit : ℝ := 32523337649474930608
def slopeCost : ℝ := (9/32)*10^40*slopeLimit

def derivativeData : Five :=
  ⟨4599117811150727247005869062633302153754892677851235139991296,
   4599117811107059884713008233263318255930420998330539250658432,
   73086705021075689623210451478582712285303539807189504,
   24061898004488611636088234725135424570856866647499776,
   2991159116157440262197629836403946344563991739626880,
   94888989317660535681880559519047798243009627988757248,
   12936817746097168477919518467419293487390819079346176⟩

def finiteData : Five :=
  ⟨4599117811150727247005869062633302153754892677851235139991296,
   4599117811107059884713008233263318255930420998330539250658432,
   73092060517558746033962451478582712285303539807189504,
   24122399634498072872183860799546294074856866647499776,
   2998493589151058444233650612023262312563991739626880,
   94905633971946951766020023725366193891009627988757248,
   12963902504256805838615097924103939119390819079346176⟩

theorem derivativeMargin : price derivativeData < (trialValue - 3/10^10)*10^60 := by
  unfold price
  rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 32), max_lt_iff]
  norm_num [leftPrice, rightPrice, derivativeData, trialValue]

theorem finiteMargin : price finiteData < (trialValue - 3/10^10)*10^60 := by
  unfold price
  rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 32), max_lt_iff]
  norm_num [leftPrice, rightPrice, finiteData, trialValue]

theorem slopeMargin :
    4 * (10^30*inputLimit) + slopeCost < (246/1000)*10^60 := by
  norm_num [inputLimit, slopeCost, slopeLimit]

theorem fromIdentity {p a b A Q r v : ℝ} (f : Five)
    (hf : f = derivativeData ∨ f = finiteData)
    (ha : 7/32 ≤ a) (hab : a ≤ b) (hm : a+b = 1/2)
    (hA : 0 ≤ A) (ht : A ≤ inputLimit)
    (hq : (23013/10000-p)*A ≤ Q)
    (hr : r ≤ charge f a b)
    (hv : v ≤ slopeCost)
    (hid : p*10^60 + 4*(10^30*Q) ≤
       f.d₀*a+f.d₁*b+r + (p-trialValue)*v) :
    p/4 < 5748897384/10^10 := by
  have h₁ : price f < trialValue*10^60 := by
    have h₂ : price f < (trialValue - 3/10^10)*10^60 := by
      rcases hf with rfl | rfl
      · exact derivativeMargin
      · exact finiteMargin
    linarith only [h₂]
  have h₂ : 4*(10^30 * inputLimit) + slopeCost ≤ (10:ℝ)^60 :=
    slopeMargin.le.trans (by norm_num)
  have hp : p < trialValue := by
    by_contra! hn
    have h₃ := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hn)
    have h₄ := mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 10^30)
    apply (not_lt.mpr hn)
    apply compare (p := p) (q := trialValue) (B := 23013/10000)
      (A := 10^30*A) (Q := 10^30*Q) (by norm_num [trialValue])
      (mul_nonneg (by norm_num) hA) (mul_le_mul_of_nonneg_left ht (by norm_num))
      h₂ _ h₁
    · exact Or.inl (hid.trans (add_le_add (byClasses f ha hab hm hr) h₃))
    · linarith only [h₄]
  unfold trialValue at hp
  linarith only [hp]

end Classes

section Paths
open Filter Topology

/-- The two Taylor inequalities use the same bound for the remainder.
The linear contribution need not have a limit. -/
theorem uniformQuadratic (p q : ℕ → ℝ) {r y C : ℝ}
    (hp : Tendsto p atTop (𝓝 r)) (hq : Tendsto q atTop (𝓝 y))
    (h : ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ n, ∃ u : ℝ,
        0 ≤ r - p n + t*u + t^2*q n + t^3*C ∧
        0 ≤ r - p n - t*u + t^2*q n + t^3*C) :
    0 ≤ y := by
  refine Variational.limitingSign y C fun t ht hu => ?_
  have he : Tendsto (fun n => r - p n + t^2*q n + t^3*C)
      atTop (𝓝 (r-r+t^2*y+t^3*C)) :=
    ((tendsto_const_nhds.sub hp).add (tendsto_const_nhds.mul hq)).add tendsto_const_nhds
  have hy : 0 ≤ r-r+t^2*y+t^3*C := by
    refine ge_of_tendsto he (Eventually.of_forall fun n => ?_)
    obtain ⟨u, h₁, h₂⟩ := h t ht hu n
    linarith only [h₁, h₂]
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < t^2)
  linarith only [hy]

/-- For the first variation an error of order two suffices. -/
theorem uniformFirst (p u : ℕ → ℝ) {r y C : ℝ}
    (hp : Tendsto p atTop (𝓝 r)) (hu : Tendsto u atTop (𝓝 y))
    (h : ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ n,
        0 ≤ r - p n + t*u n + t^2*C ∧
        0 ≤ r - p n - t*u n + t^2*C) :
    y = 0 := by
  have h₁ : 0 ≤ y := by
    refine Variational.limitingSign y C fun t ht hw => ?_
    have he : Tendsto (fun n => r - p n + t*u n + t^2*C)
        atTop (𝓝 (r-r+t*y+t^2*C)) :=
      ((tendsto_const_nhds.sub hp).add (tendsto_const_nhds.mul hu)).add tendsto_const_nhds
    have hv : 0 ≤ r-r+t*y+t^2*C :=
      ge_of_tendsto he (Eventually.of_forall fun n => (h t ht hw n).1)
    apply nonneg_of_mul_nonneg_right _ ht
    linarith only [hv]
  have h₂ : 0 ≤ -y := by
    refine Variational.limitingSign (-y) C fun t ht hw => ?_
    have he : Tendsto (fun n => r - p n - t*u n + t^2*C)
        atTop (𝓝 (r-r-t*y+t^2*C)) :=
      ((tendsto_const_nhds.sub hp).sub (tendsto_const_nhds.mul hu)).add tendsto_const_nhds
    have hv : 0 ≤ r-r-t*y+t^2*C :=
      ge_of_tendsto he (Eventually.of_forall fun n => (h t ht hw n).2)
    apply nonneg_of_mul_nonneg_right _ ht
    linarith only [hv]
  linarith only [h₁, h₂]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem evenNorm (x y z : E) (t : ℝ) :
    ‖x + t • y + t^2 • z‖^2 + ‖x - t • y + t^2 • z‖^2 =
    2 * (‖x‖^2 + t^2 * (‖y‖^2 + 2*⟪x,z⟫) + t^4 * ‖z‖^2) := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm x z]
  ring

/-- The second coefficient in the original component, expressed by
the adjoint identity, is valid for both the skew and the flag paths. -/
theorem secondCoeff (K L : E → E) (ha : ∀ x y, ⟪x,L y⟫ = ⟪K x,y⟫)
    (S g z : E) :
    -2*⟪S, (-((1:ℝ)/2)) • L (K g) - L z⟫ = ⟪K S,K g⟫ + 2*⟪K S,z⟫ := by
  rw [inner_sub_right, real_inner_smul_right, ha, ha]
  ring

theorem totalCoeff {I : Type*} [Fintype I] (K L : I → E → E)
    (ha : ∀ i x y, ⟪x,L i y⟫ = ⟪K i x,y⟫)
    (S : E) (g z : I → E) (r : ℝ) :
    r * (∑ i, ‖z i‖^2) - (‖∑ i, (K i (g i) + z i)‖^2 +
      2*⟪S, ∑ i, ((-((1:ℝ)/2)) • L i (K i (g i)) - L i (z i))⟫) =
    (∑ i, (⟪K i S,K i (g i)⟫ + 2*⟪K i S,z i⟫ + r * ‖z i‖^2)) -
      ‖∑ i, (K i (g i) + z i)‖^2 := by
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => secondCoeff (K i) (L i) (ha i) S (g i) (z i))
  rw [← Finset.mul_sum, ← inner_sum] at hs
  conv_rhs =>
    lhs
    rw [Finset.sum_add_distrib]
    rhs
    rw [← Finset.mul_sum]
  linarith only [hs]

end Paths
end
end Cloning.Projection

namespace Cloning.Game.Triangle
open Matrix
open Filter Topology
noncomputable section

theorem projectionHalf {I : Type*} [Fintype I] {M d : Mat I} {p : ℝ}
    (h : M*d = p • d) (C : Mat I) :
    avg d (C*M) = p*avg d C := by
  rw [avg, Matrix.mul_assoc, h, Matrix.mul_smul, ← Matrix.smul_mul, ← avg, avg_scale]

theorem projectionHalfLimit (p u h : ℕ → ℝ) {r v z : ℝ}
    (hp : Tendsto p atTop (𝓝 r)) (hu : Tendsto u atTop (𝓝 v))
    (hh : Tendsto h atTop (𝓝 z)) (he : ∀ n, h n = p n * u n) :
    z = r*v := by
  have ht : Tendsto h atTop (𝓝 (r*v)) := by
    rw [funext he]
    exact hp.mul hu
  exact tendsto_nhds_unique hh ht

end
end Cloning.Game.Triangle
