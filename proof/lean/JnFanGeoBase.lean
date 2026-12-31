import JnFanBase

/-! A tetrahedron with two independent twists. The mask describes
the layer losses in the common interior and closed parametrization. -/
noncomputable section
namespace Persist.Fan
open GeoJoin Reeve Finset Extension

open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000

variable {s n : ℕ}

def swap (M i : ℕ) : ℕ :=
  if i=0 then 0 else if i%M=0 then i-1 else if i%M=M-1 then i+1 else i

end Persist.Fan
