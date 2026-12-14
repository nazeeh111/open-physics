import Cloning.TriangleEvents
import Cloning.Channels

/-! # A dimension-independent comparison without a numerical certificate

We combine the two bounds with different endpoints. All statements use
the unnormalized sum of the accepting projections until the last step. -/
namespace Cloning.Game.Triangle
open Matrix
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma finish {d M : Mat I} (hd : density d) (hm : Mᴴ = M)
    {c : ℝ} (hc : 0 < c) (h : avg d (M*M) ≤ c * avg d M) : avg d M ≤ c := by
  by_contra! bad
  have b := mul_pos (lt_trans hc bad) (sub_pos.mpr bad)
  linarith only [variance hd hm,h,b]

theorem uniformThree {d E R S P Q : Mat I}
    (hd : density d) (t : Data E R S P Q)
    {u : ℝ} (hu : 1/2 < u) (he : 1 ≤ 8*u^3-6*u) :
    avg d E + avg d R + avg d S ≤ 1+u := by
  have hu1 : 0 < u := by linarith
  have hk : 1/4 < u*u := by nlinarith
  have f := compare hd t hu1 hu1 hk (l:=1) (c:=u) (by linarith only [he])
  have hh : (E+R+S)ᴴ = E+R+S := by
    rw [conjTranspose_add,conjTranspose_add,t.he.1,t.hr.1,t.hs.1]
  simp only [cross,avg_add] at f
  rw [← avg_add,← avg_add]
  apply finish hd hh (by linarith)
  simp only [Matrix.add_mul,Matrix.mul_add,t.he.2,t.hr.2,t.hs.2,avg_add]
  linarith only [f]

theorem joint {d A R S B P Q U V : Mat I}
    (hd : density d) (t : Data A R S P Q) (g : Data B R S U V)
    (ab : cross d A B ≤ 1/4*avg d A + 1/4*avg d B)
    {u : ℝ} (hu : 1/2 < u) (he : 0 ≤ (4*u)^3-(4*u)^2-20*(4*u)-12) :
    avg d A + avg d R + avg d S + avg d B ≤ 1+u := by
  have hu1 : 0 < u := by linarith
  have hk : 1/4 < u*u := by nlinarith
  have hc : (2:ℝ)^2*((u+u)/4+1/8) ≤ (u*u-1/4)*(2*(u-1/4)) := by linarith only [he]
  have f := compare hd t hu1 hu1 hk hc
  have k := compare hd g hu1 hu1 hk hc
  have hh : (A+R+S+B)ᴴ = A+R+S+B := by
    simp only [conjTranspose_add,t.he.1,t.hr.1,t.hs.1,g.he.1]
  simp only [cross,avg_add] at f k ab
  rw [← avg_add,← avg_add,← avg_add]
  apply finish hd hh (by linarith)
  simp only [Matrix.add_mul,Matrix.mul_add,t.he.2,t.hr.2,t.hs.2,g.he.2,avg_add]
  linarith only [f,k,ab]

theorem score_bound {p : ℝ} (h : p ∈ attainable)
    {u : ℝ} (hu : 1/2 < u) (he : 0 ≤ (4*u)^3-(4*u)^2-20*(4*u)-12) :
    p ≤ (1+u)/4 := by
  obtain ⟨n,m,_,_,d,A,B,hd,ha,hb,rfl⟩ := h
  have a := (endpoint ha hb 0 1 (by decide)).exchange
  have b := endpoint ha hb 1 0 (by decide)
  have k := event_pair hd ha hb (0,0) (1,1) true true
    (by decide) (by decide) (by decide) (by decide) (1/4) (1/4)
    (by norm_num) (by norm_num [overlapCost])
  have z := joint hd a b k hu he
  unfold score
  simp only [event_value]
  rw [Circuit.four]
  linarith only [z]

theorem channel_bound {p : ℝ} (h : p ∈ cptpAttainable)
    {u : ℝ} (hu : 1/2 < u) (he : 0 ≤ (4*u)^3-(4*u)^2-20*(4*u)-12) :
    p ≤ (1+u)/4 := by
  rw [cptpScores] at h
  exact score_bound h hu he

theorem interval (s : ℝ) (h : Cloning.Root s) :
    (s+4)/16 ∈ cptpAttainable ∧
    (s+4)/16 ≤ sSup cptpAttainable ∧
    sSup cptpAttainable < 577956458392242 / 10^15 := by
  have lo : (s+4)/16 ∈ cptpAttainable := cptpScores.symm ▸ Circuit.achievable h
  have b : ∀ p ∈ cptpAttainable, p ≤ (1+1311825833568965 / 10^15)/4 :=
    fun _ hp => channel_bound hp (by norm_num) (by norm_num)
  exact ⟨lo,le_csSup ⟨_,b⟩ lo,
    lt_of_le_of_lt (csSup_le ⟨_,lo⟩ b) (by norm_num)⟩

end
end Cloning.Game.Triangle
