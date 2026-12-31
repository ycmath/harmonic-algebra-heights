import JnFanBase

/-! Separate the full three-dimensional cube from its exceptional
first column. The period word can affect only the first part. -/
noncomputable section
namespace Persist.Fan
open GeoJoin Reeve Finset

open scoped Classical
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 170000
namespace Edge
variable {M : ℕ} {J : ℕ → Bool} {t q : ℂ}

def up (M r : ℕ) := (r+M-1)/M

end Edge
end Persist.Fan
