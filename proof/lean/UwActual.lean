import UhFinal
import UwHorizon

noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open PowerSeries

theorem no_fixed_height (h : ℕ) :
    ∃ (P Q : Body) (d a : ℕ), Realizes P d (a+1) ∧ Realizes Q d a ∧
      Joint.Shared P Q ∧ Hidden.EqualTo P Q h ∧
      (∀ i r, 0 < i → i ≤ h → Module.finrank ℝ (old P i r)=Module.finrank ℝ (old Q i r)) := by
  obtain ⟨P,Q,d,a,hp,hq,ho,hh,hr,_⟩ := horizon (h+1) (by omega)
  exact ⟨P,Q,d,a,hp,hq,ho,fun i hi => hh i (by omega),fun i j hi he => hr i j hi (by omega)⟩

end Persist.Horizon.Book
