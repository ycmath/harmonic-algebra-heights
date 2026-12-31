import YaHit

noncomputable section
namespace Persist.Twelve
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

namespace Read
abbrev topSet {σ : Type} [Fintype σ] (c : σ → Shape) (s : Bool) (j : ℕ) :=
  {v : σ → ℕ // size v ≤ j ∧ take s (j-size v)+pay c v ≤ 12}
abbrev tailSet {σ : Type} [Fintype σ] (c : σ → Shape) (d : ℕ) :=
  {v : σ → ℕ // ¬hit c v ∧ pay c v = d+size v}
def radix : ℕ := 2^96
end Read

end Persist.Twelve
