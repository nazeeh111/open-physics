import Cloning.Short

/-!
# Signed moment bounds from two tables

The two bare diagonal moments are kept with signs. The other moments
use five absolute-value bounds. Each table may use its own positive
tangent parameter and denominator. No bound on the number of moments,
their word lengths or the dimension of a Gram representation is needed.

The final implication takes the old signed inequality, the moment and
mass identities, and the two exact lists of coefficient totals as inputs.
It combines the signs, proves positivity of the added Gram forms and
interpolates before estimating any moment. Physical word reductions
and the calculation of integer totals are separate from this module.
-/

namespace Cloning.SignedRows
noncomputable section
open scoped RealInnerProductSpace
open Cloning.Projection

/-- The two diagonal classes followed by the five boundary classes.
Here e denotes either endpoint question and m either mixed question. -/
inductive Kind where
  | diagA
  | diagB
  | aa
  | ab
  | ae
  | bb
  | bm

/-- Raw moment bounds. The mixed inequality is quadratic so it works
for every tangent parameter, including different ones on the two rows. -/
def Matches (a b : ℝ) (m : ℝ) : Kind → Prop
  | .diagA => m = a
  | .diagB => m = b
  | .aa => |m| ≤ a
  | .ab => m^2 ≤ a*b/4
  | .ae => |m| ≤ a/4
  | .bb => |m| ≤ b
  | .bm => |m| ≤ b/2

def term (x : ℝ) : Kind → Five
  | .diagA => ⟨x,0,0,0,0,0,0⟩
  | .diagB => ⟨0,x,0,0,0,0,0⟩
  | .aa => ⟨0,0,|x|,0,0,0,0⟩
  | .ab => ⟨0,0,0,|x|,0,0,0⟩
  | .ae => ⟨0,0,0,0,|x|,0,0⟩
  | .bb => ⟨0,0,0,0,0,|x|,0⟩
  | .bm => ⟨0,0,0,0,0,0,|x|⟩

def cost (h : ℝ) (f : Five) (a b : ℝ) : ℝ :=
  f.d₀*a + f.d₁*b + Retained.fee h f a b

variable {a b h p t : ℝ}

theorem absMul {m y : ℝ} (x : ℝ) (hy : |m| ≤ y) :
    x*m ≤ |x| * y := by
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hy (abs_nonneg x)

theorem oneTerm (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 < h) (x : ℝ)
    {k : Kind} {m : ℝ} (hm : Matches a b m k) :
    x*m ≤ cost h (term x k) a b := by
  cases k <;> simp only [Matches] at hm <;>
    simp only [cost,Retained.fee,term,zero_mul,zero_add,add_zero]
  · rw [hm]
  · rw [hm]
  · exact absMul x hm
  · exact absMul x (Retained.tangent ha hb hh (by rwa [sq_abs]))
  · exact absMul x hm
  · exact absMul x hm
  · exact absMul x hm

section Table

variable {I : Type*} [Fintype I]

/-- Sum the seven entries separately. The coefficient of each moment
has already been collected over every occurrence of that moment. -/
def totals (k : I → Kind) (c : I → ℝ) : Five :=
  ⟨∑ i, (term (c i) (k i)).d₀,
   ∑ i, (term (c i) (k i)).d₁,
   ∑ i, (term (c i) (k i)).aa,
   ∑ i, (term (c i) (k i)).ab,
   ∑ i, (term (c i) (k i)).ae,
   ∑ i, (term (c i) (k i)).bb,
   ∑ i, (term (c i) (k i)).bm⟩

theorem collect (k : I → Kind) (c : I → ℝ) (h a b : ℝ) :
    cost h (totals k c) a b = ∑ i, cost h (term (c i) (k i)) a b := by
  simp only [cost,Retained.fee,totals,Finset.sum_mul,Finset.sum_add_distrib]

structure Table where
  h : ℝ
  scale : ℝ
  entries : Five

def Table.value (T : Table) (a b : ℝ) : ℝ := cost T.h T.entries a b / T.scale

/-- The supplied seven integers are the exact scaled totals. -/
def Table.records (T : Table) (k : I → Kind) (c : I → ℝ) : Prop :=
  T.entries = totals k (fun i => T.scale*c i)

/-- Endpoints for the mass of one endpoint question. -/
structure Window where
  low : ℝ
  high : ℝ
  /-- Additional restrictions on the four scalar moments. -/
  extra : ℝ → ℝ → ℝ → ℝ → Prop

structure Window.Contains (W : Window) (a b : ℝ) : Prop where
  first : 0 ≤ a
  second : 0 ≤ b
  left : W.low ≤ a
  right : a ≤ W.high
  total : a+b = 1/2

/-- The endpoint and mixed eigenvector identities in the normalized
moments, together with their Bell and three-question upper bounds. -/
structure Balances (W : Window) (p a b : ℝ) : Prop where
  endpoint : 0 ≤ a
  mixed : 0 ≤ b
  normalized : a + b = 1/2
  links : ∃ u e m : ℝ,
    (p-1)*a = 2*u+e ∧ (p-1)*b = 2*u+m ∧
    u^2 ≤ a*b/4 ∧ e ≤ a/4 ∧ 2*m+4*u ≤ (16/9)*b+(369/350)*a ∧
    W.extra a b u m

/-- The lower endpoint is checked without division. The upper endpoint
can use any verified comparison on the specified moments. -/
structure Window.Valid (W : Window) (z : ℝ) : Prop where
  center : 5/4 ≤ z
  divisor : 0 < 2*(z-1)-16/9+369/350
  lower : (2*(z-1)-16/9+369/350)*W.low ≤ z-1-8/9
  upper : ∀ {p a b : ℝ}, z ≤ p → Balances W p a b → a ≤ W.high

structure Table.Below (T : Table) (W : Window) (z : ℝ) : Prop where
  tangent : 0 < T.h
  positive : 0 < T.scale
  low : T.value W.low (1/2-W.low) < z
  high : T.value W.high (1/2-W.high) < z

theorem Table.Below.interval {T : Table} {W : Window} {z : ℝ} (ok : T.Below W z)
    (mass : W.Contains a b) :
    T.value a b < z := by
  have l := ok.low
  have r := ok.high
  let x := T.value 1 0
  let y := T.value 0 1
  have e (u v : ℝ) : T.value u v = x*u + y*v := by
    dsimp [x,y,Table.value,cost,Retained.fee]
    ring
  rw [e] at l r ⊢
  have eq := congrArg (fun t : ℝ => y*t) mass.total
  dsimp only at eq
  rcases le_total x y with h | h
  · have inc := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr mass.left)
    linarith only [inc,l,eq]
  · have inc := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr mass.right)
    linarith only [inc,r,eq]

theorem Table.Below.sum {T : Table} {W : Window} {z : ℝ} (ok : T.Below W z)
    (mass : W.Contains a b) {k : I → Kind} {c m : I → ℝ}
    (hM : ∀ i, Matches a b (m i) (k i)) (hC : T.records k c) :
    (∑ i, c i*m i) < z := by
  apply lt_of_le_of_lt _ (ok.interval mass)
  unfold Table.value
  rw [hC,collect,le_div_iff₀ ok.positive,mul_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  exact oneTerm mass.first mass.second ok.tangent _ (hM i)

/-- A certificate uses two rows at the indicated levels of four times
the probability. The lower threshold itself is in probability units. -/
structure Certificate where
  cut : ℝ
  cap : ℝ
  band : Window
  near : Table
  far : Table

structure Certificate.Valid (C : Certificate) : Prop where
  width : 4*C.cut < C.cap
  cover : C.band.Valid (4*C.cut)
  low : C.near.Below C.band (4*C.cut)
  high : C.far.Below C.band C.cap

/-- The first price is a trial chosen by the prover. The second is a
previous bound on the unknown spectral supremum. Both use the same
moments. No assertion about the signs between the endpoints is needed. -/
theorem Certificate.Valid.exclude {C : Certificate} (cert : C.Valid)
    (mass : C.band.Contains a b) (hp : p ≤ C.cap)
    {k : I → Kind} {m x y : I → ℝ}
    (hM : ∀ i, Matches a b (m i) (k i))
    (lo : C.near.records k (fun i => x i + 4*C.cut*y i))
    (hi : C.far.records k (fun i => x i + C.cap*y i))
    (bound : p ≤ ∑ i, (x i + p*y i)*m i) :
    p/4 < C.cut := by
  apply lt_of_not_ge
  intro bad
  obtain ⟨t,ht,hu,he⟩ := Retained.located cert.width
    (show 4*C.cut ≤ p by linarith only [bad]) hp
  have l := cert.low.sum mass hM lo
  have r := cert.high.sum mass hM hi
  have g := Retained.segment l r ht hu
  rw [← Retained.interpolate, ← he] at g
  exact (not_lt_of_ge bound) g

end Table

section Forms

variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

def evaluate (c m : I → ℝ) : ℝ := ∑ i, c i*m i

/-- Combine all rows on a common list of moments. -/
def combine (w : J → ℝ) (x : J → I → ℝ) (i : I) : ℝ := ∑ j, w j*x j i

theorem combine_eval (w : J → ℝ) (x : J → I → ℝ) (m : I → ℝ) :
    evaluate (combine w x) m = ∑ j, w j * evaluate (x j) m :=
  (packed_inner w x m).symm

theorem cancel (w : J → ℝ) (x y : J → I → ℝ) (m : I → ℝ)
    (rules : ∀ j, evaluate (x j) m + p*evaluate (y j) m = 0) :
    evaluate (combine w x) m + p*evaluate (combine w y) m = 0 := by
  rw [combine_eval,combine_eval,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  rw [mul_left_comm p,← mul_add,rules,mul_zero]

/-- Expansion of the square associated with one column. The inner
product of rows j and k has coefficients R j k on the moment list. -/
def square (R : K → K → I → ℝ) (x : K → ℝ) (i : I) : ℝ :=
  ∑ j, ∑ k, x j * x k * R j k i

def quadratic (A : K → K → ℝ) (x : K → ℝ) : ℝ :=
  ∑ j, ∑ k, x j*x k*A j k

theorem expand (R : K → K → I → ℝ) (x : K → ℝ) (m : I → ℝ) :
    evaluate (square R x) m = quadratic (fun j k => evaluate (R j k) m) x := by
  simp only [evaluate,square,quadratic,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum,mul_assoc]

/-- A Gram representation suffices in every real inner product space. -/
theorem gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : K → E) (x : K → ℝ) :
    quadratic (fun j k => ⟪v j,v k⟫) x = ‖∑ j, x j • v j‖^2 := by
  simp only [quadratic,← real_inner_self_eq_norm_sq,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right,mul_assoc]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_comm (v j)]

/-- Convex averages need no common vector representation. -/
theorem average (f : J → ℝ) (A : J → K → K → ℝ)
    (hw : ∀ j, 0 ≤ f j) (ps : ∀ j x, 0 ≤ quadratic (A j) x)
    (x : K → ℝ) : 0 ≤ quadratic (fun j k => ∑ i, f i*A i j k) x := by
  have h : quadratic (fun j k => ∑ i, f i*A i j k) x =
      ∑ i, f i * quadratic (A i) x := by
    unfold quadratic
    simp only [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [h]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (ps i x)

open Filter Topology in
/-- Pass to limiting pairings even when the ambient dimension changes. -/
theorem closed {S : Type*} {l : Filter S} [l.NeBot]
    (A : S → K → K → ℝ) (M : K → K → ℝ)
    (ps : ∀ n x, 0 ≤ quadratic (A n) x)
    (lim : ∀ j k, Tendsto (fun n => A n j k) l (𝓝 (M j k)))
    (x : K → ℝ) : 0 ≤ quadratic M x := by
  have h : Tendsto (fun n => quadratic (A n) x) l (𝓝 (quadratic M x)) := by
    exact tendsto_finset_sum _ fun j _ => tendsto_finset_sum _ fun k _ =>
      tendsto_const_nhds.mul (lim j k)
  exact ge_of_tendsto h (Eventually.of_forall (fun n => ps n x))

/-- Normalize the signed identity and each of the new corrections in
the same units. The independent rule multipliers may have either sign.
The entries in weight are nonnegative factors of the Gram squares. -/
structure Expansion (I J K L : Type*) where
  tag : I → Kind
  base : I → ℝ
  rate : I → ℝ
  eqBase : J → I → ℝ
  eqRate : J → I → ℝ
  multiplier : J → ℝ
  pairing : K → K → I → ℝ
  columns : L → K → ℝ
  weight : L → ℝ

namespace Expansion

variable (X : Expansion I J K L)

def correction (i : I) : ℝ := combine X.weight (fun j => square X.pairing (X.columns j)) i

def fixed (i : I) : ℝ :=
  X.base i + combine X.multiplier X.eqBase i + X.correction i

def slope (i : I) : ℝ := X.rate i + combine X.multiplier X.eqRate i

def atTrial (z : ℝ) (i : I) : ℝ := X.fixed i + z*X.slope i

/-- Separate the earlier estimate, vanishing signed identities and
the positive matrix of row moments. -/
structure Input (m : I → ℝ) (p : ℝ) : Prop where
  earlier : p ≤ evaluate X.base m + p*evaluate X.rate m
  rules : ∀ j, evaluate (X.eqBase j) m + p*evaluate (X.eqRate j) m = 0
  weights : ∀ j, 0 ≤ X.weight j
  positive : ∀ x, 0 ≤ quadratic (fun j k => evaluate (X.pairing j k) m) x

theorem corrected {m : I → ℝ} (old : X.Input m p) :
    p ≤ ∑ i, (X.fixed i + p*X.slope i)*m i := by
  have h : 0 ≤ evaluate X.correction m := by
    unfold correction
    rw [combine_eval]
    refine Finset.sum_nonneg fun j _ => mul_nonneg (old.weights j) ?_
    rw [expand]
    exact old.positive _
  have e := cancel X.multiplier X.eqBase X.eqRate m old.rules
  have id : (∑ i, (X.fixed i + p*X.slope i)*m i) =
      evaluate X.base m + evaluate (combine X.multiplier X.eqBase) m +
        evaluate X.correction m + p *
          (evaluate X.rate m + evaluate (combine X.multiplier X.eqRate) m) := by
    simp only [fixed,slope,evaluate,add_mul,mul_assoc,Finset.sum_add_distrib,
      Finset.mul_sum,mul_add]
  rw [id]
  linarith only [h,e,old.earlier]

end Expansion

end Forms

/-! ## The high-score mass interval -/

/-- The three-question inequality controls the lower endpoint.
The upper endpoint uses the comparison specified by the window. -/
theorem Balances.range {W : Window} (h : Balances W p a b) {z : ℝ}
    (band : W.Valid z) (hp : z ≤ p) :
    W.Contains a b := by
  obtain ⟨u,e,m,_,hm,_,_,h3,_⟩ := h.links
  refine ⟨h.endpoint,h.mixed,?_,band.upper hp h,h.normalized⟩
  · apply le_of_mul_le_mul_left _ band.divisor
    have t := congrArg (fun v : ℝ => z*v) h.normalized
    dsimp only at t
    linarith only [h.normalized,t,hm,h3,mul_le_mul_of_nonneg_right hp h.mixed,band.lower]

/-- A window without extra geometric information can use the
quadratic Bell overlap for its upper endpoint. -/
theorem Balances.quadratic {W : Window} (h : Balances W p a b)
    {z : ℝ} (center : 5/4 ≤ z) (upper : 1/2 ≤ (1+(z-5/4)^2)*W.high)
    (hp : z ≤ p) : a ≤ W.high := by
  obtain ⟨u,e,m,he,_,hu,hy,_,_⟩ := h.links
  have low : 0 ≤ (z-5/4)*a := mul_nonneg (sub_nonneg.mpr center) h.endpoint
  have cap : (z-5/4)*a ≤ 2*u := by
    linarith only [he,hy,mul_le_mul_of_nonneg_right hp h.endpoint]
  have sq : ((z-5/4)*a)^2 ≤ (2*u)^2 := pow_le_pow_left₀ low cap 2
  have aux : (z-5/4)^2*a ≤ b := by
    rcases h.endpoint.eq_or_lt with eq|ha
    · rw [← eq,mul_zero]
      exact h.mixed
    · apply le_of_mul_le_mul_right _ ha
      linarith only [sq,hu]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+(z-5/4)^2)
  linarith only [h.normalized,aux,upper]

section Assembly

variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

/-- Recover the input inequality from an earlier signed comparison.
The initial list c includes any long words. The two subtracted lists
are d and its slope relative to zero. -/
theorem original {U V : Type*} [Fintype U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u v : U → V) (c d r m : I → ℝ) {R : ℝ}
    (old : p + 4 * (R + ∑ j, ‖u j‖^2) / 10^8 ≤ evaluate c m)
    (kept : evaluate d m + p * evaluate r m ≤
      R + ∑ j, (2*⟪u j,v j⟫ - ‖v j‖^2)) :
    p ≤ evaluate (fun i => c i - 4*d i/10^8) m +
      p * evaluate (fun i => -4*r i/10^8) m := by
  have h := Retained.keep u v old kept
  have g : evaluate (fun i => c i - 4*d i/10^8) m =
      evaluate c m - (4/10^8)*evaluate d m := by
    unfold evaluate
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have g' : evaluate (fun i => -4*r i/10^8) m = -(4/10^8)*evaluate r m := by
    unfold evaluate
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [g,g']
  linarith only [h]

/-- The data needed to apply this certificate at a proposed score.
For a cap supplied by a previous proof only the closed interval from
four times the proposed cutoff to that cap needs to be analyzed. -/
structure Comparison (C : Certificate) (p : ℝ) (X : Expansion I J K L)
    (a b : ℝ) (m : I → ℝ) : Prop where
  mass : Balances C.band p a b
  moments : ∀ i, Matches a b (m i) (X.tag i)
  source : X.Input m p
  near : C.near.records X.tag (X.atTrial (4*C.cut))
  far : C.far.records X.tag (X.atTrial C.cap)

/-- The conclusion is strict even at a nonattained optimum. Here p
is the limiting spectral value itself, not a finite approximation. -/
theorem Certificate.Valid.strict {C : Certificate} (ok : C.Valid)
    (hp : p ≤ C.cap)
    (data : 4*C.cut ≤ p → ∃ (X : Expansion I J K L) (a b : ℝ) (m : I → ℝ),
      Comparison C p X a b m) :
    p/4 < C.cut := by
  by_cases lo : 4*C.cut ≤ p
  · obtain ⟨X,a,b,m,H⟩ := data lo
    exact ok.exclude (H.mass.range ok.cover lo) hp (x := X.fixed) (y := X.slope)
      H.moments H.near H.far (X.corrected H.source)
  · linarith only [lo]

end Assembly

section OneTrial

variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

theorem offset (x y m : I → ℝ) (p q : ℝ) :
    (∑ i, (x i + p*y i)*m i) =
      (∑ i, (x i + q*y i)*m i) + (p-q)*∑ i, y i*m i := by
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- A second route uses a table of signed slopes. If its upper
estimate is less than one, no upper endpoint of the trial interval
is needed in this comparison. -/
structure RateComparison (W : Window) (cut : ℝ) (near rate : Table) (p : ℝ)
    (X : Expansion I J K L) (a b : ℝ) (m : I → ℝ) : Prop where
  mass : Balances W p a b
  moments : ∀ i, Matches a b (m i) (X.tag i)
  source : X.Input m p
  trial : near.records X.tag (X.atTrial (4*cut))
  slope : rate.records X.tag X.slope

theorem strictRate {cut : ℝ} {near rate : Table} {W : Window}
    (lo : near.Below W (4*cut)) (slope : rate.Below W 1)
    (band : W.Valid (4*cut))
    (data : 4*cut ≤ p → ∃ (X : Expansion I J K L) (a b : ℝ) (m : I → ℝ),
      RateComparison W cut near rate p X a b m) :
    p/4 < cut := by
  apply lt_of_not_ge
  intro bad
  have lower : 4*cut ≤ p := by linarith only [bad]
  obtain ⟨X,a,b,m,H⟩ := data lower
  have mass := H.mass.range band lower
  have atAnchor := lo.sum mass H.moments H.trial
  unfold Expansion.atTrial at atAnchor
  have drift := slope.sum mass H.moments H.slope
  have high := X.corrected H.source
  rw [offset X.fixed X.slope m p (4*cut)] at high
  linarith only [high,atAnchor,mul_le_mul_of_nonneg_left drift.le (sub_nonneg.mpr lower)]

end OneTrial

end
end Cloning.SignedRows
