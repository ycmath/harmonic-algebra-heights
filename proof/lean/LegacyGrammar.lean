import WmLinear

noncomputable section
namespace Persist.Horizon.Audit.Legacy
open GeoJoin Harmonic Growth CentralJoin Reader
open scoped Classical ENat
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000

/-- The actual historical twelve-budget construction. There is NO
divisibility-chain assumption. In particular a 5-dimensional block with
one lane of weight 4 is allowed. -/
inductive Generated : Body → Prop
  | seed (t : Persist.Twelve.Data) (s : Bool) :
      Generated (Persist.Twelve.body t s)
  | insert {P Q : Body} (v : P.V) :
      Generated P → Generated Q → Generated (Vertex.S P Q v)

variable {P Q : Body}

end Persist.Horizon.Audit.Legacy
