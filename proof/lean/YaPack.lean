import YaTrade
import YfFinal
import YgQuot

noncomputable section
namespace Persist.Twelve
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

namespace Read
def head (t : Data) (s : Bool) : ℕ :=
  ∑ j ∈ range 13, genCount (body t s) 1 j * radix^j
def tail (t : Data) : ℕ :=
  ∑ d ∈ range 18, genCount (body t true) 2 (23-d) * radix^d
end Read

end Persist.Twelve
