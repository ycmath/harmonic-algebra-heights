import ShortBoundary
import UniformCone
import WmBound

noncomputable section
namespace Persist.Horizon.Audit.Diagonal
open GeoJoin Harmonic Growth CentralJoin Reader
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 230000

def diag (P : Body) : PowerSeries ℤ := PowerSeries.mk fun i =>
    (PowerSeries.coeff i (Reader.norm P)).coeff i

def atoms (l : List ℕ) : PowerSeries ℤ :=
    (l.map (fun d => 1 + PowerSeries.C (d:ℤ) * PowerSeries.X)).prod

end Persist.Horizon.Audit.Diagonal
