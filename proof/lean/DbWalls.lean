import DaBase

/-! Every supporting inequality is an integral wall of height one.
    The maximum of the walls and zero is an integer dilation threshold. -/
noncomputable section
namespace Persist.CentralJoin.Seed
open GeoJoin Finset
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 250000



lemma mode_bound (s : Bool) (h : ℝ) (a z : ℤ) (ha : a≤z)
    (hz : Cap.mode s (h-(z:ℝ))) : Cap.mode s (h-(a:ℝ)) := by
  have hl : (a:ℝ) ≤ z := by exact_mod_cast ha
  cases s <;> simp [Cap.mode] at hz ⊢ <;> linarith

end Persist.CentralJoin.Seed
