import YsOrdinary

/-! Allow an empty starting sum, and compose every nonempty term at a
    vertex. Each insertion adds ordinary dimensions exactly. A positive mass always has two actual bodies. -/
noncomputable section
namespace Persist.Twelve.Join
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

abbrev Signal := ℕ → ℕ → ℤ

variable {m k a b u v : ℕ} {f g : Signal}

end Persist.Twelve.Join
