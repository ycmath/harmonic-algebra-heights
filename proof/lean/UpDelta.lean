import UpFits

/-! Cancel the slack denominator of the signed packet exactly, exposing
its first cost, its value at grade variable one and both support bounds. -/
noncomputable section
namespace Persist.Horizon.Book
open PowerSeries
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 230000

namespace Support

def headTerms : PS := mono 3 1 + mono 4 1 + mono 5 1 - mono 6 2
def common : PS := p 1^3 * p 2 * p 3 * p 6

lemma mono_eq (n j : ℕ) : mono n j = (X : PS)^n * (C q)^j := by
  rw [←map_pow]
  apply PowerSeries.ext
  intro i
  rw [mono,coeff_monomial,coeff_mul_C,coeff_X_pow]
  split <;> simp

lemma numerator :
    (den 1 1+mono 2 1)*den 2 1*den 3 1-den 1 1*den 6 1 =
      den 1 0 * (C (q-1) * headTerms) := by
  simp only [den,headTerms,mono_eq,map_sub,map_one]
  ring

lemma den_p (a : ℕ) (h : 0<a) : den a 1 * p a=1 := den_factor a 1 h

lemma packet_true :
    packet true = factor 1 0 * ((den 1 1+mono 2 1)*den 2 1*den 3 1)*common := by
  calc
    _ = factor 1 0 * (p 1^2*p 6) * ((den 1 1+mono 2 1)*p 1) *
          (den 2 1*p 2)*(den 3 1*p 3) := by
      rw [packet,straight,add_mul,den_p _ (by decide),den_p _ (by decide),
         den_p _ (by decide),mul_one,mul_one]
    _ = _ := by unfold common;ring

lemma packet_false :
    packet false = factor 1 0 * (den 1 1*den 6 1)*common := by
  calc
    _ = factor 1 0 * p 1^2 * p 2 * p 3 * (den 1 1*p 1)*(den 6 1*p 6) := by
      rw [packet,den_p _ (by decide),den_p _ (by decide),mul_one,mul_one]
    _ = _ := by unfold common;ring

end Support
open Support

theorem delta_form :
    deltaCore = C (q-1) * headTerms * common := by
  rw [deltaCore,packet_true,packet_false,←sub_mul,←mul_sub,numerator,
    ←mul_assoc,factor_den _ _ (by decide),one_mul]

lemma delta_start :
    deltaCore = (X : PS)^3 *
      (C (q-1) * (C q + X*C q + X^2*C q - X^3*(C q)^2) * common) := by
  rw [delta_form,headTerms]
  simp only [Support.mono_eq]
  ring

theorem delta_low (n : ℕ) (hn : n<3) : cf n deltaCore=0 := by
  rw [delta_start,cf,coeff_X_pow_mul',if_neg (not_le.mpr hn)]

theorem delta_three : cf 3 deltaCore = q*(q-1) := by
  rw [delta_start,cf,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,coeff_zero_eq_constantCoeff]
  simp [common,mul_comm]

end Persist.Horizon.Book
