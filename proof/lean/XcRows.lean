import XaLog
import YhTrade
import YsList
import ZoJoint

noncomputable section
namespace Persist.Hidden
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2400000

variable {P Q : Body}

theorem old_rank (h : Joint.Shared P Q) {n : ℕ} (hn : 0<n) (j : ℕ) :
    (Module.finrank ℝ (old P n j):ℤ) - Module.finrank ℝ (old Q n j) =
    (row P n - row Q n).coeff j := by
  rw [Polynomial.coeff_sub,row,row,Face.actual,Face.actual,Face.rank,Face.rank,
    ←genCount_add,←genCount_add,h.2.2.2.2 n j hn,Nat.cast_add,Nat.cast_add]
  ring

theorem old_equal (h : Joint.Shared P Q) {m : ℕ} (e : EqualTo P Q m)
    (n j : ℕ) (hn : 0<n) (h₁ : n ≤ m) :
    Module.finrank ℝ (old P n j) = Module.finrank ℝ (old Q n j) := by
  have a := old_rank h hn j
  rw [e n h₁,sub_self,Polynomial.coeff_zero] at a
  omega

end Persist.Hidden
