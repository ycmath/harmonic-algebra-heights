import RkBottom
import UiFlip

noncomputable section
namespace Persist.Growth.Parity
open GeoJoin Reeve Polynomial Finset
open scoped Classical
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000

variable {P Q : Body} {N D : BiPoly} {s : Bool}

/-- The degree in height of the highest harmonic coefficient. -/
def infinity {s : Bool} {P : Body} (h : RationalAt s P) : ℤ :=
  (ht (RationalSeries.num (F:=series s P) h) : ℤ) -
    ht (RationalSeries.denom (F:=series s P) h)

theorem inf_value [Nonempty P.V] (h : RationalAt s P)
    (hc : Clearing (series s P) N D) :
    infinity h = (ht N : ℤ) - ht D := by
  let g := RationalSeries.rep (F:=series s P) h
  have hz := (model s P).nz
  have hi := congrArg ht (g.cross hc)
  rw [ht_mul (g.num_ne hz) hc.nz,ht_mul (hc.num_ne hz) g.nz] at hi
  unfold infinity
  omega

end Persist.Growth.Parity
