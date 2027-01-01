import Cloning.SignedRows
import Cloning.SignedMass
import Cloning.SignedModel

/-!
# Exact arithmetic for the signed comparison

The cutoff is in probability units. Both endpoint tables and the
signed slope table are recorded in spectral units. We check the
mass window, all six strict inequalities and the gain in the cutoff.
The last theorem applies to the unrestricted channel game under the
stated moment hypotheses, including the correspondence of the tables
to the collected word coefficients.
-/

namespace Cloning.SignedTrial
noncomputable section
open Cloning.SignedRows

def bound : ℝ := 28744482941053578733/50000000000000000000
def h : ℝ := 1061997/1000000
def band : Window := ⟨4379/20000, 23498041/100000000, SignedMass.stronger⟩

def near : Table :=
  ⟨h, 1012500000000000000000000000000000000000000000000000000000000000000000,
    ⟨4656606214542722919247427180100404603298652818839255579241187200000000,
      4656606212227175975695028073524835423282259744951814991291662400000000,
      26085487214646599975033288551852982225821573056694041600000000,
      22204175128397174269729063329788590450485386736963110400000000,
      6155257943063783501314452484885755118186005462085944000000000,
      7492739603002371778426945510220992130771497543538918400000000,
      2416748411507115633250276372249033311313662184345334400000000⟩⟩

def far : Table :=
  ⟨h, 81000000000000000000000000000000000000000000000000000000000000,
    ⟨372528496533586755420404316237409263753080706905950046339294976,
      372528497139880645163996118714204288159244100864773679303332992,
      3521330203564631540924389371421794180435706475464476672,
      8845102385658247673867947996474995983527140107409841920,
      4036871264504200527848456982680528505703263938183575680,
      1057185169348252499051557706564460792675219716516886528,
      1794183658542369883104600991208524125425986283774846208⟩⟩

def rate : Table :=
  ⟨h, 81000000000000000000000000000000000000000000000000,
    ⟨-2024427087356843581159873112640000000000000000000,
      519763419161836423121682255168000000000000000000,
      5421593175948986594489409518208000000000000000000,
      22973441579667677463032277325728000000000000000000,
      11454101922366802543986930926304000000000000000000,
      1473591820297411352178241615584000000000000000000,
      5147877475741385972137003326144000000000000000000⟩⟩

def test : Certificate := ⟨bound, Retained.trial, band, near, far⟩

theorem parameters : 229955863/10^8 ≤ 4*bound ∧ 4*bound < Retained.trial ∧
    bound < Short.bound := by
  norm_num [bound,Retained.trial,Short.bound]

theorem window : band.Valid (4*bound) := by
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [bound]
  · norm_num [bound]
  · norm_num [bound,band]
  · intro p a b hp h
    obtain ⟨u,e,m,he,hm,_,hy,_,hx⟩ := h.links
    have hi := SignedMass.shifted (parameters.1.trans hp)
      h.endpoint h.mixed h.normalized he hm hy hx
    exact hi.le.trans (by norm_num [band])

set_option maxHeartbeats 2000000 in
theorem nearSigns : near.Below band (4*bound) := by
  constructor <;> norm_num [Table.value,cost,Retained.fee,near,h,band,bound]

set_option maxHeartbeats 2000000 in
theorem farSigns : far.Below band Retained.trial := by
  constructor <;> norm_num [Table.value,cost,Retained.fee,far,h,band,Retained.trial]

set_option maxHeartbeats 2000000 in
theorem rateSigns : rate.Below band 1 := by
  constructor <;> norm_num [Table.value,cost,Retained.fee,rate,h,band]

theorem valid : test.Valid :=
  ⟨parameters.2.1,window,nearSigns,farSigns⟩

/-- An exact check of the numerical size of the remaining interval. -/
theorem width {s : ℝ} (hs : Root s) : bound - (s+4)/16 < 7450261544110678/10^20 := by
  let t : ℝ := 16 * (57481515620563046788964/10^23) - 4
  have low : poly t < 0 := by norm_num [t,poly]
  have le : t ≤ s := by
    by_contra! hlt
    have step := poly_strict (show 5 ≤ s by linarith [hs.lo]) hlt
    exact not_lt_of_ge (le_of_eq hs.zero.symm) (step.trans low)
  dsimp [t] at le
  unfold bound
  linarith only [le]

variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    {p : ℝ}

/-- Two endpoints. The earlier estimate supplies the starting cap. -/
theorem strict (hp : p ≤ Retained.trial)
    (data : 4*bound ≤ p → ∃ (X : Expansion I J K L) (a b : ℝ) (m : I → ℝ),
      Comparison test p X a b m) : p/4 < bound :=
  valid.strict hp data

/-- One endpoint and the slope suffice with no starting cap. -/
theorem single (data : 4*bound ≤ p →
    ∃ (X : Expansion I J K L) (a b : ℝ) (m : I → ℝ),
      RateComparison band bound near rate p X a b m) : p/4 < bound :=
  strictRate nearSigns rateSigns window data

/-- The spectral quantity p may be four times the game supremum
or a larger comparison value. The lower bound is attained by an
explicit channel strategy. Only the upper bound uses the hypotheses
about the signed expansion. -/
theorem interval {s : ℝ} (hs : Root s) (transfer : sSup Game.cptpAttainable ≤ p/4)
    (data : 4*bound ≤ p → ∃ (X : Expansion I J K L) (a b : ℝ) (m : I → ℝ),
      RateComparison band bound near rate p X a b m) :
    (s+4)/16 ∈ Game.cptpAttainable ∧
    (s+4)/16 ≤ sSup Game.cptpAttainable ∧
    sSup Game.cptpAttainable < bound ∧
    sSup Game.cptpAttainable - (s+4)/16 < 7450261544110678/10^20 := by
  obtain ⟨achieved,low,_⟩ := Game.Triangle.interval s hs
  have high := lt_of_le_of_lt transfer (single data)
  exact ⟨achieved,low,high,(sub_lt_sub_right high _).trans (width hs)⟩

open Filter Topology SignedGame

/-- Specialization to the actual channel game. No larger comparison
value is assumed. The supplied evidence may use a subsequence of
a maximizing sequence to obtain convergent probe and Gram pairings. -/
theorem fromGame {r : ℝ} (hr : Root r)
    (data : 4*bound ≤ value → ∀ s : ℕ → Sample,
      Tendsto (fun n => (s n).energy) atTop (𝓝 value) →
      ∃ (φ : ℕ → ℕ) (X : Expansion I J K L) (a b : ℝ) (m : I → ℝ),
        StrictMono φ ∧
        SignedModel.Witness (s ∘ φ) band bound near rate X a b m) :
    (r+4)/16 ∈ Game.cptpAttainable ∧
    (r+4)/16 ≤ sSup Game.cptpAttainable ∧
    sSup Game.cptpAttainable < bound ∧
    sSup Game.cptpAttainable - (r+4)/16 < 7450261544110678/10^20 := by
  obtain ⟨s,top⟩ := maximizing
  apply interval (I := I) (J := J) (K := K) (L := L) hr ((transfer positive).mp optimal)
  intro high
  obtain ⟨φ,X,a,b,m,sub,wit⟩ := data high s top
  exact ⟨X,a,b,m,wit.comparison (top.comp sub.tendsto_atTop)⟩

end
end Cloning.SignedTrial
