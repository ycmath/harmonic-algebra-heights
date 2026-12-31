import HcGrid

noncomputable section
namespace Persist.UnitGap
open GeoJoin Harmonic Finset Growth
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 250000

open Harmonic.Stack
def turn (k : ℕ) : ℕ := Fan.swap 3 k

theorem turn_turn (k : ℕ) : turn (turn k) = k :=
  Fan.swap_twice ⟨3,1,1,by decide,by decide,by decide,by decide,by decide⟩ k

lemma turn_inj : Function.Injective turn := Function.LeftInverse.injective turn_turn

end Persist.UnitGap
