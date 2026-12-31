import UkLow
import UqFinal

/-! The first unrestricted coefficient of a difference of logarithmic
derivatives equals the height times the difference of the actual rows. -/
noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

variable {P Q : Body} {k n : ℕ} {t : Trace}

lemma grades_unit (P : Body) : PowerSeries.constantCoeff (grades P) = 1 := by
  rw [←PowerSeries.coeff_zero_eq_constantCoeff]
  exact (actual_grades P).at_zero

lemma lower_cancel (P Q : Body) (k : ℕ)
    (hl : ∀ i, i < k → row P i = row Q i)
    (hs : ∀ i, 1 ≤ i → i < k → cf i (jet (grades P) - jet (grades Q)) = 0) :
    cf k (jet (grades P) - jet (grades Q)) =
      (k : Pol) * (row P k - row Q k) := by
  have hsum :
      (∑ i ∈ range k, cf i (jet (grades P)) * cf (k-i) (grades P)) =
      (∑ i ∈ range k, cf i (jet (grades Q)) * cf (k-i) (grades Q)) := by
    refine sum_congr rfl (fun i hi => ?_)
    have hi' := mem_range.mp hi
    by_cases h0 : i=0
    · subst i
      rw [cf,PowerSeries.coeff_zero_eq_constantCoeff,jet_zero,jet_zero,zero_mul,zero_mul]
    have hj := hs i (by omega) hi'
    rw [map_sub,sub_eq_zero] at hj
    rw [hj,show cf (k-i) (grades P) = cf (k-i) (grades Q) from hl _ (by omega)]
  rw [map_sub,jet_rec _ (grades_unit P),jet_rec _ (grades_unit Q),hsum,
      sub_sub_sub_cancel_right,mul_sub]
  rfl

lemma rows_silent (hj : jet (grades P) - jet (grades Q) = t.2.2)
    (hs : silent n t) : Hidden.EqualTo P Q n := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases hz : k=0
    · subst k
      rw [row_zero,row_zero]
    have he := lower_cancel P Q k (fun i hi => ih i hi (hi.le.trans hk))
      (fun i hi hlt => by rw [hj];exact hs i hi (hlt.le.trans hk))
    rw [hj,hs k (by omega) hk] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr hz))

lemma paid_rows (hj : jet (grades P) - jet (grades Q) = t.2.2)
    (hs : silent n t) :
    cf (n+1) t.2.2 = ((n+1 : ℕ) : Pol) * (row P (n+1) - row Q (n+1)) := by
  have he := rows_silent hj hs
  rw [←hj]
  exact lower_cancel P Q (n+1) (fun i hi => he i (Nat.le_of_lt_succ hi))
    (fun i hi hlt => by rw [hj]; exact hs i hi (Nat.le_of_lt_succ hlt))

theorem paid {d M B n : ℕ} {t : Trace} (ht : t ∈ Cells d M B) (hs : silent n t) :
    ∃ f : Pol, cf (n+1) t.2.2 = ((n+1 : ℕ) : Pol) * f := by
  obtain ⟨P,Q,_,_,_,_,_,_,_,hj,_⟩ := actual ht
  exact ⟨row P (n+1) - row Q (n+1),paid_rows hj hs⟩

end Persist.Horizon.Book
