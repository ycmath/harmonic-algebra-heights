import DiTheorem
import MhSheets
import VsTransfer

noncomputable section
namespace Persist.Joint
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

def pay {σ : Type} [Fintype σ] (w x : σ → ℕ) := ∑ i, w i*x i

end Persist.Joint
