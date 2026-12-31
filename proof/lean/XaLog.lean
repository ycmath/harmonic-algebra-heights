import YmCode

noncomputable section
namespace Persist.Hidden
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open Polynomial

def EqualTo (P Q : Body) (m : ℕ) := ∀ n : ℕ, n ≤ m → row P n = row Q n

end Persist.Hidden
