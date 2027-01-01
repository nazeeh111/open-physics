import Saari.ForceTaylor
import Saari.Shell

/-!
# Four compact groups in an arbitrary finite Newtonian system

The conditional weights w a i are the fraction of group a at body i.
For a partition, put w a i = m i / M a on that group and zero elsewhere.
The force calculation uses the mass decomposition, positivity, and the
within-group radius bound. It requires no bound on internal accelerations.
-/

noncomputable section
open Finset Real Set
namespace Saari.Cloud
open Mechanics Shell

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def avg (w : ι → ℝ) (x : ι → E) : E := ∑ i, w i • x i

def centers (w : Fin 4 → ι → ℝ) (x : ι → E) (a : Fin 4) : E := avg (w a) x

structure Groups (m : ι → ℝ) (M : Fin 4 → ℝ) (w : Fin 4 → ι → ℝ) : Prop where
  pos : ∀ a, 0 < M a
  total : ∑ a, M a = 1
  nonneg : ∀ a i, 0 ≤ w a i
  prob : ∀ a, ∑ i, w a i = 1
  split : ∀ i, m i = ∑ a, M a * w a i

def Small (w : Fin 4 → ι → ℝ) (x : ι → E) : Prop :=
  ∀ a i, 0 < w a i → ‖x i - centers w x a‖ ≤ 1 / 700

lemma avg_const {w : ι → ℝ} (hw : ∑ i, w i = 1) (y : E) :
    avg w (fun _ => y) = y := by
  rw [avg, ← sum_smul, hw, one_smul]

lemma avg_sub (w : ι → ℝ) (f g : ι → E) :
    avg w (fun i => f i - g i) = avg w f - avg w g := by
  simp only [avg, smul_sub, sum_sub_distrib]

lemma avg_add (w : ι → ℝ) (f g : ι → E) :
    avg w (fun i => f i + g i) = avg w f + avg w g := by
  simp only [avg, smul_add, sum_add_distrib]

lemma avg_map (w : ι → ℝ) (L : E →ₗ[ℝ] E) (f : ι → E) :
    avg w (fun i => L (f i)) = L (avg w f) := by
  simp only [avg, map_sum, map_smul]

lemma avg_bound {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (f : ι → E) {c : ℝ} (hf : ∀ i, 0 < w i → ‖f i‖ ≤ c) : ‖avg w f‖ ≤ c := by
  unfold avg
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, w i * c := by
      apply sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i)]
      rcases (hw i).eq_or_lt with hi | hi
      · rw [← hi, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hf i hi) (hw i)
    _ = _ := by rw [← sum_mul,hs,one_mul]

lemma avg_swap (w : ι → ℝ) (M : Fin 4 → ℝ) (f : ι → Fin 4 → E) :
    avg w (fun i => avg M (f i)) = avg M (fun a => avg w (fun i => f i a)) := by
  simp only [avg,smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

variable {m : ι → ℝ} {M : Fin 4 → ℝ} {w : Fin 4 → ι → ℝ}

lemma avg_split (g : Groups m M w) (f : ι → E) :
    avg m f = avg M (fun a => avg (w a) f) := by
  simp only [avg, g.split, sum_smul, mul_smul, smul_sum]
  rw [sum_comm]

lemma acceleration_avg (m : ι → ℝ) (x : ι → E) (i : ι) :
    acceleration 1 m x i = avg m (fun j => pull (x j - x i)) := by
  unfold acceleration avg pull
  refine sum_congr rfl fun j _ => ?_
  rw [smul_smul, norm_sub_rev (x j), ← neg_sub (x i) (x j), smul_neg, ← neg_smul]
  congr 1
  ring

def pairMean (a b : ι → ℝ) (x : ι → E) : E :=
  avg a (fun i => avg b (fun j => pull (x j - x i)))

lemma pairMean_self (a : ι → ℝ) (x : ι → E) : pairMean a a x = 0 := by
  unfold pairMean
  simp_rw [← acceleration_avg]
  exact net_force 1 a x

lemma centers_acceleration (g : Groups m M w) (x : ι → E) (a : Fin 4) :
    centers w (acceleration 1 m x) a = avg M (fun b => pairMean (w a) (w b) x) := by
  unfold centers pairMean
  simp only [funext (acceleration_avg m x), avg_split g]
  exact avg_swap (w a) M (fun i b => avg (w b) (fun j => pull (x j - x i)))

/-- First moments cancel, even when the two groups have different masses. -/
lemma pairMean_error (g : Groups m M w) {x : ι → E} (hx : Small w x)
    {a b : Fin 4} (hb : 1 ≤ ‖centers w x b - centers w x a‖) :
    ‖pairMean (w a) (w b) x - pull (centers w x b - centers w x a)‖ ≤ 1/10000 := by
  let y := centers w x b - centers w x a
  let F := fun i j => pull (x j - x i)
  let A := fun i j => pull y + linearPart y (x j - x i - y)
  have hA : avg (w a) (fun i => avg (w b) (A i)) = pull y := by
    simp only [A, avg_add, avg_sub, avg_map, avg_const (g.prob a), avg_const (g.prob b)]
    change pull y + (linearPart y) (y-y) = pull y
    rw [sub_self, map_zero, add_zero]
  have he (i j : ι) (hi : 0 < w a i) (hj : 0 < w b j) : ‖F i j - A i j‖ ≤ 1/10000 := by
    have hd : ‖x j - x i - y‖ ≤ 1/350 := by
      have id : x j - x i - y = (x j - centers w x b) - (x i - centers w x a) := by
        unfold y
        abel
      rw [id]
      exact (norm_sub_le _ _).trans (by linarith only [hx a i hi,hx b j hj])
    refine (pull_taylor hb hd).trans ?_
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hd 2]
  have hd : ‖avg (w a) (fun i => avg (w b) (fun j => F i j - A i j))‖ ≤ 1/10000 := by
    refine avg_bound (g.nonneg a) (g.prob a) _ (fun i hi => ?_)
    exact avg_bound (g.nonneg b) (g.prob b) _ (fun j hj => he i j hi hj)
  simp only [avg_sub, hA] at hd
  exact hd

theorem centers_near_gravity (g : Groups m M w) {x : ι → E}
    (hx : Small w x) (hs : InShell (centers w x)) :
    NearGravity M (centers w x) (centers w (acceleration 1 m x)) := by
  refine ⟨0,fun a => ?_⟩
  rw [sub_zero, centers_acceleration g, acceleration_avg, ← avg_sub]
  refine avg_bound (fun i => (g.pos i).le) g.total _ (fun b _ => ?_)
  by_cases hab : b = a
  · subst b
    simp [pairMean_self,pull]
  · exact pairMean_error g hx (hs b a hab).1

/-- Four compact groups cannot all keep their mutual center distances in
the shell for the comparison interval, regardless of their internal motions. -/
theorem cluster_escape [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 3)
    {q v : ℝ → ι → E} {S : Set ℝ} (sol : SolutionOn 1 m S q v)
    (g : Groups m M w) (hsmall : ∀ t ∈ S, Small w (q t))
    (a b : ℝ) (hb : b^2 = freqSq⁻¹)
    (htime : ∀ t ∈ Icc (-(π/2)) (π/2), a + b*t ∈ S) :
    ∃ t ∈ S, ∃ i j, i ≠ j ∧
      (‖centers w (q t) i - centers w (q t) j‖ < 1 ∨
       h < ‖centers w (q t) i - centers w (q t) j‖) := by
  by_contra! hinside
  have hs (t : ℝ) (ht : t ∈ S) : InShell (centers w (q t)) :=
    fun i j hij => hinside t ht i j hij
  let X := fun t => centers w (q t)
  let V := fun t => centers w (v t)
  let U := fun t => centers w (acceleration 1 m (q t))
  have hX (t : ℝ) (ht : t ∈ S) (i : Fin 4) :
      HasDerivWithinAt (fun s => X s i) (V t i) S t := by
    unfold X V centers avg
    exact HasDerivWithinAt.sum fun j _ => (sol.dq t ht j).const_smul (w i j)
  have hV (t : ℝ) (ht : t ∈ S) (i : Fin 4) :
      HasDerivWithinAt (fun s => V s i) (U t i) S t := by
    unfold V U centers avg
    exact HasDerivWithinAt.sum fun j _ => (sol.dv t ht j).const_smul (w i j)
  obtain ⟨u,hu,i,j,hij,he⟩ := forced_escape hdim g.pos g.total hX hV
    (fun t ht => centers_near_gravity g (hsmall t ht) (hs t ht)) a b hb htime
  exact (not_lt_of_ge (hinside _ (htime u hu) i j hij).1) <|
    he.resolve_right (not_lt_of_ge (hinside _ (htime u hu) i j hij).2)

end Saari.Cloud
