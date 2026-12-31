import WcNormalized

noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open PowerSeries

variable {d M B n : ℕ} {t : Trace} {F : PS} {P Q : Body}

theorem agrees.rows (a : agrees n t F) (hf : constantCoeff F=1)
    (hj : jet (grades P)-jet (grades Q)=t.2.2) :
    ∀ i, i≤n → cf i (grades P) = cf i (grades Q*F) := by
  have hq : constantCoeff (grades Q*F)=1 := by rw [map_mul,grades_unit,hf,one_mul]
  exact fun i hi => jet_agree_rows (grades_unit P) hq (n+1) (a.cancel hf hj) i
    (Nat.lt_succ_of_le hi)

/-- A genuine residual row pays for division by the height. -/
theorem agrees.paid (a : agrees n t F) (hf : constantCoeff F=1)
    (ht : t∈Cells d M B) :
    ∃ p : Pol, cf (n+1) t.2.2 - cf (n+1) (jet F)=((n+1:ℕ):Pol)*p := by
  obtain ⟨P,Q,_,_,_,_,_,_,_,hj,_⟩ := actual ht
  have hq : constantCoeff (grades Q*F)=1 := by rw [map_mul,grades_unit,hf,one_mul]
  have hr := a.rows hf hj
  have he := jet_cancel_top (grades_unit P) hq (n+1)
    (fun i hi => hr i (Nat.le_of_lt_succ hi)) (a.cancel hf hj)
  refine ⟨cf (n+1) (grades P) - cf (n+1) (grades Q * F),?_⟩
  refine Eq.trans ?_ he
  rw [←hj,map_sub,jet_mul _ _ (grades_unit Q) hf,map_add]
  abel

end Persist.Horizon.Book
