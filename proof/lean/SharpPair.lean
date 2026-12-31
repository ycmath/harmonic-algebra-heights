import Realization

/-! One unit transferred after any prescribed number of indistinguishable
rows while the intrinsic maximum principal height increases by one. -/
noncomputable section
namespace Persist.Horizon.Audit.Cone
open GeoJoin Harmonic Growth CentralJoin Reader Book Finset
open scoped Classical ENat
set_option maxHeartbeats 2200000

theorem sharp (h : ℕ) (hh : 1 ≤ h) :
    let j := Persist.Horizon.Range.cap h
    ∃ (P Q : Body) (d b : ℕ), Observed P d (b+1) ∧ Observed Q d b ∧ 0 < b ∧
      Joint.Shared P Q ∧ (∀ i, i≤h → row P i = row Q i) ∧
      (∀ i k, 0 < i → i ≤ h → Module.finrank ℝ (old P i k) = Module.finrank ℝ (old Q i k)) ∧
      row P (h+1)-row Q (h+1) = move j ∧
      (∀ k, (Module.finrank ℝ (old P (h+1) k) : ℤ) - Module.finrank ℝ (old Q (h+1) k) =
        (if k=j+2 then (1:ℤ) else 0) - (if k=j+1 then (1:ℤ) else 0)) ∧
      (¬ Nonempty ((algebra P) ≃+* (algebra Q))) ∧
      Cycle.signal d P ≠ Cycle.signal d Q := by
  obtain ⟨P,Q,d,b,p,q,hp,hq,hb,hs,eq,r,u,v,_⟩ := paired_horizon h hh
  refine ⟨P,Q,d,b,observed p hp,observed q hq,hb,hs,eq,r,u,v,
      rings_differ p q hp hq (by omega),?_⟩
  intro e
  exact Nat.succ_ne_self b (Cycle.signal_separates p q hp hq e)
end Persist.Horizon.Audit.Cone
