import Steps

noncomputable section
namespace Persist.Horizon.Audit.Cycle
open Polynomial
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 180000
open GeoJoin Reeve Growth CentralJoin Reader
open scoped Classical
variable {P : Body} {d a : ℕ} {N D : BiPoly}

/-- Infinity value as an equation of polynomial coefficients.
The two presentations need not be identical, primitive or reduced. -/
lemma end_value (h : Reader.Certified P d a)
    (hc : Clearing (Reader.norm P) N D) (hn : N.natDegree ≤ d) (hd : D.natDegree ≤ d) :
    N.coeff d * ((-1)^d*X^d) = D.coeff d * X^a := by
  obtain ⟨w,A,B,hf,hA,hB⟩ := h.fraction
  have eq : (↑(N * B : BiPoly) : GradedSeries) = ↑(D * A : BiPoly) := by
    rw [coe_mul,coe_mul,←hc.eq,←hf.eq]
    ring
  have e := congrArg (PowerSeries.coeff (d+d)) eq
  rw [coeff_coe,coeff_coe,coeff_mul_add_eq_of_natDegree_le hn hB.bound,
    coeff_mul_add_eq_of_natDegree_le hd hA.bound,hA.coeff,hB.coeff,pow_add,pow_add] at e
  apply mul_right_cancel₀ (show (X:ℤ[X])^w ≠ 0 from pow_ne_zero _ X_ne_zero)
  linear_combination e

/-- Shift the observation sequence back by one height, clearing all
    negative grading exponents in that step. -/
def extended (P : Body) (d a : ℕ) : GradedSeries :=
    PowerSeries.C (X^a) + PowerSeries.X * (PowerSeries.C ((-1)^d * X^d) * grades P)

theorem extend_zero (x : ℤ) :
    atRow x (extended P d a) 0 = x^a := by
  rw [atRow,extended,map_add,PowerSeries.coeff_zero_X_mul,
    add_zero,PowerSeries.coeff_zero_C,eval_pow,eval_X]

theorem extend_succ (x : ℤ) (n : ℕ) :
    atRow x (extended P d a) (n+1) = (-x)^d * sample P x n := by
  rw [atRow,extended,map_add,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C,if_neg (Nat.succ_ne_zero n),zero_add,eval_mul,eval_mul,
    eval_pow,eval_pow,eval_neg,eval_one,eval_X,← mul_pow,neg_one_mul,sample]
end Persist.Horizon.Audit.Cycle
