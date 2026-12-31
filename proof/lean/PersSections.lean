import PersBase

/-! Arithmetic sections in the dilation coordinate only. -/
noncomputable section
namespace Persist
open Polynomial Reeve
set_option maxHeartbeats 1400000

theorem bn_coe (a b : ℕ) : (bn a b : GradedSeries) = binomialFactor a b := by
  simp [bn,binomialFactor]

end Persist
