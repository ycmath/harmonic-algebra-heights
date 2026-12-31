import WaLattice

noncomputable section
namespace Persist.UnitGap
open GeoJoin Harmonic Finset Growth
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 250000

def wob (k : ℕ) := k+if k=0 then 0 else 1

end Persist.UnitGap
