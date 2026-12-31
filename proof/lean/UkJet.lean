import UkActions

noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open PowerSeries

theorem jet_times (F : PS) (hf : constantCoeff F=1) :
    jet F * F = X * PowerSeries.derivative Pol F := by
  rw [jet,mul_assoc,inv,PowerSeries.invOfUnit_mul _ 1 hf,mul_one]

private theorem deriv_two {T : Type} [CommRing T] (F G : PowerSeries T) :
    PowerSeries.derivative T (F*G)=F*PowerSeries.derivative T G + G*PowerSeries.derivative T F :=
  (PowerSeries.derivative T).leibniz F G

theorem jet_mul (F G : PS) (hf : constantCoeff F=1) (hg : constantCoeff G=1) :
    jet (F*G) = jet F + jet G := by
  have h : constantCoeff (F*G)=1 := by rw [map_mul,hf,hg,mul_one]
  have hh : (jet F + jet G) * (F*G) = X * PowerSeries.derivative Pol (F*G) := by
    rw [add_mul,←mul_assoc,jet_times _ hf,mul_comm F G,←mul_assoc (jet G),jet_times _ hg,
      deriv_two]
    ring
  rw [jet,←hh,mul_assoc,inv,PowerSeries.mul_invOfUnit _ 1 h,mul_one]

@[simp] theorem jet_zero (F : PS) : constantCoeff (jet F)=0 := by simp [jet]

theorem jet_rec (F : PS) (hf : constantCoeff F=1) (n : ℕ) :
    cf n (jet F) = (n:Pol) * cf n F -
      ∑ i ∈ range n, cf i (jet F) * cf (n-i) F := by
  have h := congrArg (cf n) (jet_times F hf)
  simp only [cf,coeff_mul n (jet F) F,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ,tsub_self,coeff_zero_eq_constantCoeff,hf,mul_one] at h
  have hm : cf n (X * PowerSeries.derivative Pol F) = (n:Pol) * cf n F := by
    cases n with
    | zero => simp [cf,coeff_zero_eq_constantCoeff]
    | succ n =>
      rw [show (X : PS)=X^1 by rw [pow_one],cf,coeff_X_pow_mul,
        coeff_derivative,Nat.cast_add,Nat.cast_one,mul_comm]
  rw [cf] at hm
  rw [hm] at h
  rw [cf,eq_sub_iff_add_eq,add_comm]
  exact h

end Persist.Horizon.Book
