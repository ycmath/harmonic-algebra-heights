import WfExtra
import WfSample
import WfSeed

/-! Each seed can choose a different scale. Both constructions permit
arbitrary trees, and every choice of insertion vertex is allowed. -/
noncomputable section
namespace Persist.Horizon.Reader
open GeoJoin Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 220000

inductive Family : Body → Prop
  | point : Family GeoJoin.pure
  | seed [sc : Scale] (t : Data) (s : Bool) : Family (body t s)
  | insert {P Q : Body} (v : P.V) : Family P → Family Q → Family (Vertex.S P Q v)
  | double {P Q : Body} : Family P → Family Q → Family (D P Q)

theorem Family.segment : Family (D GeoJoin.pure GeoJoin.pure) :=
  Family.double Family.point Family.point

end Persist.Horizon.Reader
