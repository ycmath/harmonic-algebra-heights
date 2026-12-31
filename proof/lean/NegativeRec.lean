import NegativeHeight

noncomputable section
namespace Persist.Horizon.Audit.Cycle
open Polynomial
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 180000
open GeoJoin Reeve Growth CentralJoin Reader
open scoped Classical
variable {P : Body} {d a : ℕ} {N D : BiPoly}

lemma extended_clearing (hc : Clearing (Reader.norm P) N D) (d a : ℕ) :
    ((bn 1 0 * D : BiPoly) : GradedSeries) * extended P d a =
      PowerSeries.C (X^a) * ((D : GradedSeries) - PowerSeries.X * (D : GradedSeries)) +
        PowerSeries.X * (PowerSeries.C ((-1)^d * X^d) * (N : GradedSeries)) := by
  rw [extended,coe_mul,←hc.eq,Reader.norm,
    show (bn 1 0 : GradedSeries) = 1-PowerSeries.X by simp [bn]]
  ring

lemma beyond (h : Reader.Certified P d a)
    (hc : Clearing (Reader.norm P) N D) (hn : N.natDegree ≤ d) (hd : D.natDegree ≤ d)
    (i : ℕ) (hi : d ≤ i) :
    PowerSeries.coeff (i+1)
      (((bn 1 0 * D : BiPoly) : GradedSeries) * extended P d a) = 0 := by
  rw [extended_clearing hc,map_add,PowerSeries.coeff_C_mul,map_sub,
    PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_C_mul,
    coeff_coe,coeff_coe,coeff_coe,
    coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega : d < i+1))]
  rcases hi.eq_or_lt with eq|ht
  · subst i
    linear_combination end_value h hc hn hd
  rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt ht),
    coeff_eq_zero_of_natDegree_lt (hn.trans_lt ht)]
  ring

theorem extended_recurrence (p : Family P) (h : Reader.Certified P d a) (x : ℤ) :
    ∃ l : List ℕ, l.length=d+1 ∧ ∀ i, iter x l (atRow x (extended P d a)) i = 0 := by
  obtain ⟨l,N,hl,_,hn,hc⟩ := family_poles p
  rw [h.real.2.2.1] at hl hn
  have hd := pole_degree l
  rw [hl] at hd
  refine ⟨0::l,by simp [hl],fun i => ?_⟩
  rw [←shift,List.length_cons,hl,←Nat.add_assoc,denomList_cons,atRow,
    beyond h hc hn hd _ (by omega),eval_zero]
end Persist.Horizon.Audit.Cycle
