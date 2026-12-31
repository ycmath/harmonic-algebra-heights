import GradedCore
import RaSupply
import RjReciprocal
import RfGeneration

noncomputable section
namespace Persist.Growth.Parity
open GeoJoin Reeve Polynomial Finset
open scoped Classical
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000

/- Leading (q,t)-bidegrees and the even-height projector. -/
def ht (F : BiPoly) : ℕ := (Growth.flip F).leadingCoeff.natDegree

theorem ht_mul {F G : BiPoly} (hf : F≠0) (hg : G≠0) : ht (F*G) = ht F+ht G := by
  rw [ht,ht,ht,map_mul,leadingCoeff_mul,natDegree_mul
    (leadingCoeff_ne_zero.mpr (flip_ne.mpr hf))
    (leadingCoeff_ne_zero.mpr (flip_ne.mpr hg))]

end Persist.Growth.Parity
