import UnProduct

/-! A denominator in charge d is a denominator in height one after
extraction. Its logarithmic derivative is common to both packets. -/
noncomputable section
namespace Persist.Horizon.Book.Mixed
open PowerSeries Finset
set_option maxHeartbeats 2200000

lemma shift_coeff (d i n : ℕ) (Y : PS) :
    cf (d*(n+1)) (mono d i * Y) = q^i * cf (d*n) Y := by
  rw [mul_add,mul_one,mono,monomial_eq_C_mul_X_pow,mul_assoc,
    cf,coeff_C_mul,coeff_X_pow_mul]

lemma pull_den (d : ℕ) (hd : 0<d) (i : ℕ) (Y : PS) :
    extractRows d (den d i * Y) = den 1 i * extractRows d Y := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff,hd]
  | succ n =>
    change cf (n+1) _ = cf (n+1) _
    have h1 := shift_coeff 1 i n (extractRows d Y)
    rw [one_mul,one_mul] at h1
    rw [extract_cf,den,den,sub_mul,sub_mul,one_mul,one_mul,
      map_sub,map_sub,shift_coeff,h1,extract_cf,extract_cf]

def obs (d n : ℕ) (Y : PS) :=
  cf n (jet (extractRows d (packet true * Y))) -
  cf n (jet (extractRows d (packet false * Y)))

lemma obs_inert (d : ℕ) (hd : 0<d) (n : ℕ) : inert d (obs d n) := by
  intro i Y hy
  have eq (s : Bool) : jet (extractRows d (packet s * (Y * den d i))) =
      jet (den 1 i) + jet (extractRows d (packet s * Y)) := by
    rw [←mul_assoc,mul_comm _ (den d i),pull_den d hd,
      jet_mul _ _ (den_zero 1 i (by decide)) (by simp [hy])]
  rw [obs,obs,eq,eq,map_add,map_add,add_sub_add_left_eq_sub]

lemma early_equal (d : ℕ) (Y Z : PS) (h : (X:PS)^d ∣ Y-Z) :
    second d Y = second d Z := by
  apply sum_congr rfl
  intro j hj
  have hc := X_pow_dvd_iff.mp (dvd_mul_of_dvd_right h straight) j (mem_range.mp hj)
  rw [mul_sub,map_sub] at hc
  rw [cf,sub_eq_zero.mp hc]

lemma second_inert (d : ℕ) : inert d (second d) := by
  intro i Y _
  apply early_equal
  rw [den,mul_sub,mul_one,sub_right_comm,sub_self,zero_sub]
  exact dvd_neg.mpr (dvd_mul_of_dvd_right (mono_div _ _ _ le_rfl) _)

lemma second_low (d r : ℕ) (hr : 2≤r) : Low d r 1 (second d) := by
  rw [Low]
  intro a ha
  rw [Low]
  intro Y _
  rw [delta,sub_eq_zero]
  apply early_equal
  rw [←sub_mul,difference]
  exact dvd_mul_of_dvd_left
    (dvd_trans (pow_dvd_pow _ (Nat.le_succ d)) (norm_div d r a hr ha)) _

end Persist.Horizon.Book.Mixed
