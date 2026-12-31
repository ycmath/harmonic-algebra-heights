import ShortBoundary

noncomputable section
namespace Persist.Horizon.Audit
open GeoJoin Finset Reeve Polynomial Growth CentralJoin Reader
open scoped Classical
set_option maxHeartbeats 2000000

variable {P Q : Body} {d : ℕ} {N M D E : BiPoly}

lemma cross_eq (p : Clearing (Reader.norm P) N D) (q : Clearing (Reader.norm Q) M E) :
    (1-PowerSeries.X : GradedSeries) *
      (((D*E : BiPoly) : GradedSeries) * (grades P - grades Q)) =
    ((N*E - M*D : BiPoly) : GradedSeries) := by
  have hh : (bn 1 0 : GradedSeries) = 1 - PowerSeries.X := by
    simp [bn]
  rw [Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_mul,Polynomial.coe_mul,
    ← p.eq,← q.eq,Reader.norm,Reader.norm,hh]
  ring

lemma cross_one [Nonempty P.V] [Nonempty Q.V] (x : ℤ)
    (p : Clearing (Reader.norm P) N D) (q : Clearing (Reader.norm Q) M E)
    (h : dim P = dim Q) :
    ((N*E - M*D).map (evalRingHom x)).eval 1 = 0 := by
  rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,
      eval_sub,eval_mul,eval_mul,boundary x p,boundary x q,h]
  ring

lemma init_sum {T : BiPoly} {F : GradedSeries}
    (e : (1 - PowerSeries.X)*F = (T : GradedSeries)) (x : ℤ) (i : ℕ) :
    (PowerSeries.coeff i F).eval x =
      ∑ j ∈ range (i+1), (T.map (evalRingHom x)).coeff j := by
  rw [sub_mul,one_mul] at e
  induction i with
  | zero =>
    have h := congrArg (PowerSeries.coeff 0) e
    rw [map_sub,PowerSeries.coeff_zero_X_mul,sub_zero,coeff_coe] at h
    rw [h,Nat.zero_add,sum_range_one,coeff_map,coe_evalRingHom]
  | succ i ih =>
    have h := congrArg (PowerSeries.coeff (i+1)) e
    rw [map_sub,PowerSeries.coeff_succ_X_mul,coeff_coe,sub_eq_iff_eq_add] at h
    rw [sum_range_succ,h,eval_add,ih,coeff_map,coe_evalRingHom,add_comm]

lemma large_row {F : GradedSeries} {T : BiPoly} {x : ℤ}
    (e : (1 - PowerSeries.X)*F = (T : GradedSeries))
    (he : (T.map (evalRingHom x)).eval 1 = 0) (i : ℕ) (hi : T.natDegree ≤ i) :
    (PowerSeries.coeff i F).eval x = 0 := by
  rw [init_sum e]
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_map_le.trans hi))] at he
  simpa only [one_pow,mul_one] using he
end Persist.Horizon.Audit
