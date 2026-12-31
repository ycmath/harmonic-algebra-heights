import JoinCard
import JoinDual
import JoinGeoHull
import JoinLift

noncomputable section
namespace GeoJoin
open Finset Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
variable {n j k d m L : ℕ}

def merge {P Q : Body} (A : Code P) (B : Code Q) :=
  joined A B (liftProbe A B)

end GeoJoin
