import Q733.Graph
import Q733.Support
import Mathlib.Tactic.FinCases

/-! Two graph encoders that detect every required label except one.
The Boolean parameter selects the weight of the exception. -/
namespace Q733.Binary.Graph
noncomputable section

open Matrix Finset
open scoped Matrix
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

def edges : Bool → Edges
  | false => [(1,2),(0,3),(2,3),(0,4),(1,4),(0,5)]
  | true => [(0,5),(5,2),(2,3),(3,4),(4,1),(1,6),(6,0)]

def codes : Bool → Fin 4 → Ket
  | false => ![0, ![1,1,1,0,0,0,1], ![0,0,0,1,1,0,1], ![1,1,1,1,1,0,0]]
  | true => ![0, ![1,1,1,0,1,1,0], ![1,1,1,1,0,0,1], ![0,0,0,1,1,1,1]]

def exception : Bool → Label
  | false => atSite 6 0
  | true => atSite 1 0 + atSite 2 0

def exampleV (b : Bool) : Frame 4 := frame (edges b) (codes b)

def readBits (b : Bool) (x : Ket) : Fin 5 → Bit :=
  if b then
    ![x 0+x 1, x 0+x 2, x 1+x 3+x 5, x 2+x 4+x 6, x 4+x 5]
  else
    ![x 5, x 3+x 4, x 0+x 1, x 0+x 2, x 1+x 3+x 6]

def unpack (x : Fin 5 → Bit) : ℕ :=
  (x 0).val + 2*(x 1).val + 4*(x 2).val + 8*(x 3).val + 16*(x 4).val

def lookup : Bool → Site → Fin 3 → ℕ
  | false => ![![17,12,29],![10,20,30],![6,8,14],![4,18,22],
               ![24,2,26],![12,1,13],![0,16,16]]
  | true => ![![28,3,31],![16,5,21],![16,10,26],![18,4,22],
              ![1,24,25],![9,20,29],![6,8,14]]

def flag (b : Bool) (p : Label) := readBits b (shift (edges b) p)

lemma inj_codes (b : Bool) : Function.Injective (codes b) := by
  have h : ∀ g i j, codes g i = codes g j → i=j := by decide +kernel
  exact fun i j => h b i j

lemma read_sum (b : Bool) (x y : Ket) :
    readBits b (x+y) = readBits b x + readBits b y := by
  funext i
  cases b <;> fin_cases i <;> simp [readBits] <;> ring

lemma linear_flag (b : Bool) (p q : Label) :
    flag b (p+q) = flag b p + flag b q := by
  rw [flag,shift_add,read_sum]
  rfl

lemma read_codes (b : Bool) (i : Fin 4) : readBits b (codes b i) = 0 := by
  have h : ∀ g k j, readBits g (codes g k) j = 0 := by decide +kernel
  exact funext (h b i)

lemma valid (b : Bool) {p : Label} (h : flag b p ≠ 0) : detected (exampleV b) p := by
  apply vanish
  intro i j eq
  apply h
  rw [flag,eq,read_sum,read_codes,read_codes,add_zero]

lemma numeric (b : Bool) (i : Site) (a : Fin 3) :
    unpack (flag b (atSite i a)) = lookup b i a := by
  have h : ∀ g k t, unpack (flag g (atSite k t)) = lookup g k t := by
    decide +kernel
  exact h b i a

lemma zero_entry : ∀ b i a, lookup b i a = 0 → b=false ∧ i=6 ∧ a=0 := by
  decide +kernel

lemma collisions : ∀ b (i j : Site) (a c : Fin 3),
    i < j → lookup b i a = lookup b j c →
    (b=false ∧ i=0 ∧ j=5 ∧ a=1 ∧ c=0) ∨ (b=true ∧ i=1 ∧ j=2 ∧ a=0 ∧ c=0) := by
  decide +kernel

lemma detected_single {b : Bool} {i : Site} {a : Fin 3}
    (h : atSite i a ≠ exception b) : detected (exampleV b) (atSite i a) := by
  apply valid
  intro hz
  have e : lookup b i a = 0 := (numeric b i a).symm.trans (congrArg unpack hz)
  obtain ⟨rfl,rfl,rfl⟩ := zero_entry b i a e
  exact h rfl

lemma harmless : detected (exampleV false) (atSite 0 1+atSite 5 0) := by
  let p := atSite 0 1+atSite 5 0
  have hs : shift (edges false) p = 0 := by
    have hg : ∀ i, shift (edges false) (atSite 0 1+atSite 5 0) i = 0 := by decide +kernel
    exact funext hg
  have hz : ∀ i, char (codes false i) p.1 = 1 := by
    intro i
    have e : p.1 = Pi.single 5 (1:Bit) := by
      have hu : ∀ k, (atSite 0 1+atSite 5 0).1 k =
          (Pi.single 5 (1:Bit) : Ket) k := by decide +kernel
      exact funext hu
    have t : ∀ j, codes false j 5 = 0 := by decide +kernel
    rw [e,char_swap,char_single,t,mul_zero,sign_zero]
  exact ⟨_,diagonal (inj_codes false) hs hz⟩

lemma detected_ordered {b : Bool} {i j : Site} {a c : Fin 3} (hij : i<j)
    (h : atSite i a+atSite j c ≠ exception b) :
    detected (exampleV b) (atSite i a+atSite j c) := by
  by_cases hq : flag b (atSite i a+atSite j c) = 0
  · rw [linear_flag] at hq
    have eq : flag b (atSite i a) = flag b (atSite j c) := by
      funext l
      have u : flag b (atSite i a) l + flag b (atSite j c) l = 0 := congrFun hq l
      have m : ∀ x y : Bit, x+y=0 → x=y := by decide +kernel
      exact m _ _ u
    have e : lookup b i a = lookup b j c :=
      ((numeric b i a).symm.trans (congrArg unpack eq)).trans (numeric b j c)
    rcases collisions b i j a c hij e with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩
    · exact harmless
    · exact False.elim (h rfl)
  exact valid b hq

theorem all_other (b : Bool) : Almost (exampleV b) (exception b) := by
  intro p hl hu he
  rcases (show wt p=1 ∨ wt p=2 by omega) with hw|hw
  · obtain ⟨i,a,rfl⟩ := weight1_form hw
    exact detected_single he
  obtain ⟨i,a,j,c,hij,rfl⟩ := weight2_form hw
  rcases lt_or_gt_of_ne hij with hi | hi
  · exact detected_ordered hi he
  rw [add_comm] at he ⊢
  exact detected_ordered hi he

theorem example_isometry (b : Bool) : (exampleV b)ᴴ * exampleV b = 1 :=
  isometry (edges b) (inj_codes b)

theorem fails_exception (b : Bool) : ¬ detected (exampleV b) (exception b) := by
  intro h
  have hf (p : Label) (hl : 1 ≤ wt p) (hu : wt p ≤ 2) : detected (exampleV b) p := by
    by_cases he : p = exception b
    · exact he.symm ▸ h
    exact all_other b p hl hu he
  exact (by decide : ¬ 4 ≤ 3) (all_tests (example_isometry b) hf)

lemma exceptions_wt (b : Bool) : wt (exception b) = if b then 2 else 1 := by
  cases b
  · exact wt_first (6,0)
  · exact wt_pair (by decide : (1:Site) ≠ 2) 0 0

end
end Q733.Binary.Graph
