import Layers
import WindowAcceptance
import Mathlib.Tactic.FieldSimp

/-! Ordered conditional tests on a positive fraction of the time steps.
The supplied interactions are Hilbert projection comparisons, once per
matching layer. Neither an exponential bound on a physical correlator
nor a lower bound on the physical spectrum occurs in the input. -/

noncomputable section
open scoped InnerProductSpace ComplexOrder
open ContinuousLinearMap
open YangMills.Transfer YangMills.Ratios YangMills.Bridge YangMills.Window

namespace YangMills.Angle
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A comparison of two successive squared predictions. The error
allowance is checked against the actual layer budgets. -/
def Paid (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (start finish p allowance : ℝ) : Prop :=
  ∃ (k : ℕ) (u v t s C S e R : ℕ → ℝ), Strip F k u v t s C S e R ∧
    start = (u 0)^2+(v k)^2 ∧ finish = (v k)^2 ∧
    0 < p-(1-p)*(S k)^2 ∧
    p*(1-p)*(S k+C k)^2*R 0 ≤ (p-(1-p)*(S k)^2)*allowance

theorem Paid.bound {start finish p allowance : ℝ} (hp : p < 1)
    (h : Paid F start finish p allowance) : finish ≤ p*start+allowance := by
  obtain ⟨k,u,v,t,s,C,S,e,R,hk,rfl,rfl,margin,price⟩ := h
  apply sub_le_iff_le_add'.mp
  exact le_of_mul_le_mul_left ((hk.regression p hp margin).trans price) margin

def count (active : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | i+1 => if active i then count active i + 1 else count active i

theorem pass (p B a : ℝ) (hp : 0 ≤ p) (hp1 : p < 1)
    (ha : 0 ≤ a) (n : ℕ) (w : ℕ → ℝ) (active : ℕ → Bool)
    (init : w 0 ≤ B)
    (step : ∀ i < n, if active i then Paid F (w i) (w (i+1)) p a
                                     else w (i+1) ≤ w i) :
    w n ≤ p^(count active n)*B + (n:ℝ)*a := by
  induction n with
  | zero => simpa [count] using init
  | succ i ih =>
    have prev := ih (fun j hj => step j (by omega))
    have h := step i (by omega)
    rw [count,Nat.cast_succ]
    split
    next good =>
      rw [if_pos good] at h
      rw [pow_succ']
      have pa : p*((i:ℝ)*a) ≤ (i:ℝ)*a :=
        mul_le_of_le_one_left (by positivity) hp1.le
      linarith only [h.bound hp1,pa,mul_le_mul_of_nonneg_left prev hp]
    next bad =>
      rw [if_neg bad] at h
      linarith only [ha,h,prev]

def pulse (n : ℕ) (b : ℝ) (i : ℕ) := if i = n then b else 0

theorem terminal (r b : ℝ) (n : ℕ) (hn : 0 < n) :
    errors r (fun i => pulse n b (i+1)) n = b := by
  have pre (j : ℕ) (hj : j < n) : errors r (fun i => pulse n b (i+1)) j = 0 := by
    induction j with
    | zero => rfl
    | succ i ih =>
      rw [errors,ih (by omega)]
      simp [pulse,ne_of_lt hj]
  cases n with
  | zero => omega
  | succ i =>
    rw [errors,pre i (by omega)]
    simp [pulse]

/-- x is the finite raw curve. The last two entries in the second
difference are controlled by the two distinct reflection cuts and
the unused part of the circle. The final budget uses only the measured
allowances, the count of active steps, and the mark bound. -/
def Trials (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (d : ℕ → ℝ) (p r : ℝ) : Prop :=
  ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∀ q : ℝ, r < q →
    ∃ (k l : ℕ) (B a δ : ℝ) (x w : ℕ → ℝ) (active : ℕ → Bool),
      0 < l ∧ 0 ≤ B ∧ 0 ≤ a ∧ w 0 ≤ B ∧
      (∀ i < j+k+1, if active i then Paid F (w i) (w (i+1)) p a
                       else w (i+1) ≤ w i) ∧
      Dec x (j+k+1) ≤ w (j+k+1)+δ ∧
      0 ≤ x (j+k+1+1) ∧ x (j+k+1+1+l) ≤ B ∧
      (∀ i < l, 0 ≤ Dec (Dec x) (j+k+1+i)) ∧
      0 ≤ Dec (Dec x) j ∧
      Dec (Dec x) j ≤ Dec d j + ε ∧
      Dec d (j+1) ≤ Dec (Dec x) (j+1) + ε ∧
      (∀ i < k, Dec (Dec x) (j+i+1)^2 ≤ Dec (Dec x) (j+i)*Dec (Dec x) (j+i+2)) ∧
      r^(j+k+1)*B+(p^(count active (j+k+1))*B+((j+k+1:ℕ):ℝ)*a+δ)+B/(l:ℝ)
        ≤ q^k*ε

theorem windows {d : ℕ → ℝ} {p r c : ℝ} (hp : 0 ≤ p)
    (hp1 : p < 1) (data : Trials F d p r) : Windows d c r := by
  intro j ε hε q hq
  obtain ⟨k,l,B,a,δ,x,w,active,hl,hB,ha,init,st,ends,lower,upper,conv,
          nn,near1,near2,shape,paid⟩ := data j ε hε q hq
  let n := j+k+1
  let total := p^(count active n)*B+(n:ℝ)*a+δ
  have h : Dec x n ≤ total := by
    have z := pass p B a hp hp1 ha n w active init st
    unfold total
    exact ends.trans (by linarith only [z])
  refine ⟨k,l,B,x,pulse n total,fun i => pulse n total (i+1),?_,nn,near1,near2,shape,?_⟩
  · refine ⟨hl,lower,upper,conv,?_,?_,?_⟩
    · simpa [pulse,n] using hB
    · simpa [pulse,n] using h
    · intro i hi
      have h0 : pulse n total i=0 := if_neg (ne_of_lt hi)
      rw [h0]
      linarith
  · rw [terminal _ _ _ (by omega)]
    exact paid
end YangMills.Angle

namespace Challenge
open YangMills.Angle
variable {Z I : Type*} [TopologicalSpace Z] {V : Z → Type*}
  [∀ z, NormedAddCommGroup (V z)] [∀ z, InnerProductSpace ℂ (V z)]
  [∀ z, CompleteSpace (V z)]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem ordered_strips (L : Average Z) (W : ∀ z, Heat (V z))
    (H : ∀ z, Hamiltonian (V z)) (word : ∀ z, I → V z)
    (s h p r : ℝ) (hs : 0 < s) (hh : 0 < h)
    (hp : 0 ≤ p) (hp1 : p < 1) (hr : 0 < r) (hr1 : r < 1)
    (law : ∀ z, related (W z) (H z))
    (hd : ∀ z, Dense (Submodule.span ℂ (Set.range (word z)) : Set (V z)))
    (ct0 : ∀ i, Continuous (fun z => diagonal (W z) (word z i) s h 0))
    (ct : ∀ i n, Continuous (differenceAt W word s h i n))
    (data : ∀ i, Trials F (fun j => L.val (differenceAt W word s h i j)) p r)
    (z : Z) :
    physicalTest (W z) Set.univ s h r ∧
      ∀ a : ℝ, 0 < a → a < -Real.log r/h → inverseAt (H z) (a:ℂ) := by
  let c := r/(1+r)
  have pos : 0 < 1+r := by positivity
  have small : c < 1 := (div_lt_iff₀ pos).mpr (by linarith)
  have cr : (1-c)*r=c := by
    unfold c
    field_simp
  exact growing_windows L W H word s h c r hs hh small hr hr1 cr law hd ct0 ct
    (fun i => windows hp hp1 (data i)) z
end Challenge

#print axioms YangMills.Angle.Paid.bound
#print axioms YangMills.Angle.pass
#print axioms YangMills.Angle.terminal
#print axioms YangMills.Angle.windows
#print axioms Challenge.ordered_strips

