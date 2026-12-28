import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact entropy bounds for a rank-two example. The input to this file
is the pair of binary entropy formulas from the two outcome tables,
together with the two marginal spectra and the joint spectrum. The
strict inequalities use comparisons of natural numbers. -/

namespace CQC.Tilt
open Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

/-- Store two positive integers without performing a division. -/
structure Ratio where
  num : ℕ
  den : ℕ
  num_pos : 0 < num
  den_pos : 0 < den

def pair (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : Ratio :=
  ⟨(a+b)^(a+b),a^a*b^b,by positivity, by positivity⟩

namespace Ratio
def times (q r : Ratio) : Ratio :=
  ⟨q.num*r.num,q.den*r.den,mul_pos q.num_pos r.num_pos,mul_pos q.den_pos r.den_pos⟩

def power (q : Ratio) (n : ℕ) : Ratio :=
  ⟨q.num^n,q.den^n,pow_pos q.num_pos _,pow_pos q.den_pos _⟩

def flip (q : Ratio) : Ratio := ⟨q.den,q.num,q.den_pos,q.num_pos⟩

noncomputable def value (q : Ratio) : ℝ := log q.num - log q.den

theorem num_real (q : Ratio) : 0 < (q.num : ℝ) := Nat.cast_pos.mpr q.num_pos
theorem den_real (q : Ratio) : 0 < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos

theorem times_value (q r : Ratio) : (q.times r).value = q.value+r.value := by
  simp only [value,times,Nat.cast_mul]
  rw [log_mul q.num_real.ne' r.num_real.ne', log_mul q.den_real.ne' r.den_real.ne']
  ring

theorem power_value (q : Ratio) (n : ℕ) : (q.power n).value = n*q.value := by
  simp only [value,power,Nat.cast_pow,log_pow]
  ring

theorem flip_value (q : Ratio) : q.flip.value = -q.value := by
  simp only [value,flip]
  ring

theorem lower (q : Ratio) {n k : ℕ} (h : 2^k*q.den^n < q.num^n) :
    (k : ℝ)*log 2 < n*q.value := by
  have e : (2 : ℝ)^k*(q.den : ℝ)^n < (q.num : ℝ)^n := by exact_mod_cast h
  have g := Real.log_lt_log (mul_pos (pow_pos (by norm_num : (0:ℝ)<2) k)
    (pow_pos q.den_real n)) e
  rw [log_mul (by positivity) (pow_pos q.den_real n).ne',log_pow,log_pow,log_pow] at g
  unfold value
  linarith

theorem upper (q : Ratio) {n k : ℕ} (h : q.num^n < 2^k*q.den^n) :
    n*q.value < (k : ℝ)*log 2 := by
  have e : (q.num : ℝ)^n < (2 : ℝ)^k*(q.den : ℝ)^n := by exact_mod_cast h
  have g := Real.log_lt_log (pow_pos q.num_real n) e
  rw [log_mul (by positivity) (pow_pos q.den_real n).ne',log_pow,log_pow,log_pow] at g
  unfold value
  linarith
end Ratio

noncomputable def bin (p : ℝ) : ℝ := -(p*log p + (1-p)*log (1-p))

theorem log_pair (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (pair a b ha hb).value = ((a:ℝ)+b)*bin ((a:ℝ)/(a+b)) := by
  have u : (0:ℝ) < a := Nat.cast_pos.mpr ha
  have v : (0:ℝ) < b := Nat.cast_pos.mpr hb
  have e : (0:ℝ) < (a:ℝ)+b := add_pos u v
  have t : 1-(a:ℝ)/(a+b) = (b:ℝ)/(a+b) := by field_simp
  simp only [Ratio.value,pair,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,bin,t]
  rw [log_mul (pow_pos u a).ne' (pow_pos v b).ne', log_pow,log_pow,log_pow,
      log_div u.ne' e.ne', log_div v.ne' e.ne']
  field_simp
  ring

/-- All four quantities below are in nats. The division by log 2 is
made in the statement of the final theorem. -/
noncomputable def IQ : ℝ := bin (593/850)-bin (1/170)
noncomputable def IR : ℝ := bin (451/850)-bin (577/850)/3-2*bin (388/850)/3
noncomputable def quantum : ℝ := 2*bin (3/10)-bin (1/4)
noncomputable def gap : ℝ := quantum-IQ-IR

def certificate : Ratio :=
  let n := ((pair 3 7 (by decide) (by decide)).power 1020).times
    (((pair 1 169 (by decide) (by decide)).power 30).times
    (((pair 577 273 (by decide) (by decide)).power 2).times
     ((pair 388 462 (by decide) (by decide)).power 4)))
  let d := ((pair 1 3 (by decide) (by decide)).power 1275).times
    (((pair 593 257 (by decide) (by decide)).power 6).times
     ((pair 451 399 (by decide) (by decide)).power 6))
  n.times d.flip

theorem scaled : certificate.value = 5100*gap := by
  simp only [certificate,Ratio.times_value,Ratio.flip_value,Ratio.power_value,log_pair]
  unfold gap quantum IQ IR
  norm_num
  ring

theorem integer_lower : 2^4427*certificate.den^10 < certificate.num^10 := by decide +kernel
theorem integer_upper : certificate.num^7 < 2^3099*certificate.den^7 := by decide +kernel

theorem exact_bracket :
    (4427:ℝ)/51000 < gap / log 2 ∧ gap / log 2 < (3099:ℝ)/35700 := by
  have a := certificate.lower integer_lower
  have b := certificate.upper integer_upper
  rw [scaled] at a b
  norm_num at a b
  have h : 0 < log 2 := Real.log_pos (by norm_num)
  exact ⟨(lt_div_iff₀ h).mpr (by linarith),(div_lt_iff₀ h).mpr (by linarith)⟩

theorem gap_bits :
    (8680:ℝ)/100000 < gap / log 2 ∧ gap / log 2 < (8681:ℝ)/100000 := by
  exact ⟨lt_trans (by norm_num) exact_bracket.1,lt_trans exact_bracket.2 (by norm_num)⟩

#print axioms log_pair
#print axioms scaled
#print axioms integer_lower
#print axioms integer_upper
#print axioms exact_bracket
#print axioms gap_bits
end CQC.Tilt
