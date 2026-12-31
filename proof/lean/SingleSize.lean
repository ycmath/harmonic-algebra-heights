import SingleHeight

noncomputable section
namespace Persist.Horizon.Audit.Cycle
open Polynomial
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 180000
open GeoJoin Reeve Growth CentralJoin Reader
open scoped Classical
variable {P : Body} {d a : ℕ} {N D : BiPoly}

lemma bound_aux (x : ℕ) :
    3^Nat.clog 3 (x+1) ≤ 3*x+1 := by
  rcases Nat.eq_zero_or_pos x with rfl|hx
  · simp
  have hs := Nat.clog_pos (by decide : 1 < 3) (by omega : 1 < x+1)
  have ht := Nat.pow_pred_clog_lt_self (by decide : 1 < 3) (by omega : 1 < x+1)
  have e : 3^(Nat.clog 3 (x+1)).pred * 3 = 3^Nat.clog 3 (x+1) := by
    rw [← pow_succ]
    exact congrArg (fun n : ℕ => 3^n) (Nat.succ_pred_eq_of_pos hs)
  omega

theorem alphabet_bound (d : ℕ) : alphabet d ≤ 9*(d/12)+3 := by
  rw [alphabet,pow_succ,precision]
  have := bound_aux (d/12)
  omega

theorem height_bound (d : ℕ) :
    height d+1 ≤ 2*(3*d+1)*(3*(d/12)+1) := by
  rw [height,Nat.sub_add_cancel (stage_height_pos _ _),period]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (bound_aux d)) (bound_aux (d/12))

def signal (d : ℕ) (P : Body) : ZMod (alphabet d) := (sample P 2 (height d) : ℤ)

theorem signal_reads (p : Family P) (h : Realizes P d a) :
    Answer d (sample P 2 (height d)) a :=
  ((single_height p h.2.2.1).2 a).mpr h.2.2.2.2.2.2.2

theorem signal_separates {Q : Body} {b : ℕ} (p : Family P) (q : Family Q)
    (ha : Realizes P d a) (hb : Realizes Q d b)
    (eq : signal d P = signal d Q) : a=b := by
  have h := (ZMod.intCast_eq_intCast_iff _ _ _).mp eq
  have hp := signal_reads p ha
  have hq := signal_reads q hb
  exact unique hp ⟨hq.1,(h.mul_left _).trans hq.2⟩

end Persist.Horizon.Audit.Cycle
