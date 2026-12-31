import MfLift

noncomputable section
namespace Persist.Sheets
open GeoJoin Harmonic Finset Growth
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 250000

open Growth.Parity

/-- A fixed ambient grading pattern. The choice of flags will be invisible to it. -/
def same (P Q : Body) := ∀ n j, 0<n → genCount P n j = genCount Q n j

end Persist.Sheets
