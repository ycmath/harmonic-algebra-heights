import WdLaw

noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open PowerSeries

theorem one_request {h m d a b : ℕ} {P Q : Body} {f : Pol}
    (p : Realizes P d a) (r : Realizes Q d b) (s : Joint.Shared P Q)
    (e : RelativeRows (h+1) m P Q (monomial (h+1) f)) :
    Seen h P Q (q^m*f) := by
  have diff (i : ℕ) (hi : i≤h+1) :
      row P i-row Q i=q^m*cf i (monomial (h+1) f * grades Q) := by
    change cf i (grades P)-cf i (grades Q)=_
    rw [e _ hi,targetSeries,mul_add,mul_one,map_add,add_sub_cancel_left,
      show grades Q*(C (q^m) * monomial (h+1) f) =
        C (q^m) * (monomial (h+1) f * grades Q) by ring,cf,coeff_C_mul]
  have hs : Hidden.EqualTo P Q h := by
    intro i hi
    apply sub_eq_zero.mp
    rw [diff i (by omega),cf,coeff_mul]
    convert mul_zero (q^m) using 2
    apply sum_eq_zero
    intro v hv
    have := mem_antidiagonal.mp hv
    rw [coeff_monomial,if_neg (by omega),zero_mul]
  have dg : row P (h+1)-row Q (h+1)=q^m*f := by
    rw [diff _ le_rfl,cf,coeff_mul,sum_eq_single_of_mem (s:=Finset.antidiagonal (h+1)) (h+1,0) (mem_antidiagonal.mpr rfl)]
    · simp [coeff_zero_eq_constantCoeff,grades_unit]
    intro v hv hn
    have := mem_antidiagonal.mp hv
    have hx : v.1 ≠ h+1 := fun b => hn (Prod.ext b (by simp;omega))
    rw [coeff_monomial,if_neg hx,zero_mul]
  refine ⟨s,hs,?_,Hidden.old_equal s hs,dg,?_⟩
  · intro j hj
    rw [(Joint.Trade.Threshold.from_realizes p).open_series,
        (Joint.Trade.Threshold.from_realizes r).open_series]
    cases j with
    | zero => simp [cf]
    | succ i =>
      rw [cf,coeff_succ_X_mul,coeff_succ_X_mul]
      exact hs _ (by omega)
  intro j
  rw [Hidden.old_rank s (by omega),dg]

end Persist.Horizon.Book
