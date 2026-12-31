import YuFast
import YvFast

noncomputable section
namespace Persist.Twelve
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000
namespace Read

def fastMore (L : List Shape) : ℕ :=
  fastLater (outside (seq true L)) (ones (seq true L)) 17 1

theorem fastMore_eq (t : Data) (L : List Shape) (h : inputs t=L) :
    more L=fastMore L := by
  rw [←h,more,fastMore,fastLater_eq]
  exact (reorder t true).2.symm

lemma fast_moved {t : Data} {L : List Shape} {n : ℤ} (h : inputs t=L)
    (hn : fastMoved L=n) : moved L=n := (fastMoved_eq t L h).trans hn
lemma fast_more {t : Data} {L : List Shape} {n : ℕ} (h : inputs t=L)
    (hn : fastMore L=n) : more L=n := (fastMore_eq t L h).trans hn

end Read

end Persist.Twelve
