import Poles
import ZeroRows

noncomputable section
namespace Persist.Horizon.Audit
open GeoJoin Reeve Polynomial Growth CentralJoin Reader
open scoped Classical
set_option maxHeartbeats 2000000

def atRow (x : ℤ) (F : GradedSeries) (i : ℕ) := (PowerSeries.coeff i F).eval x

theorem bin_step (x : ℤ) (e : ℕ) (F : GradedSeries) (i : ℕ) :
    atRow x ((bn 1 e : GradedSeries) * F) (i+1) =
      step (x^e) (atRow x F) i := by
  rw [step, atRow, bn, pow_one, coe_sub, coe_one, coe_mul, coe_C, coe_X,
    sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul, eval_sub, eval_mul, eval_pow, eval_X]
  rfl

theorem shift (x : ℤ) (l : List ℕ) (F : GradedSeries) (i : ℕ) :
    atRow x ((denomList l : GradedSeries)*F) (i+l.length) = iter x l (atRow x F) i := by
  induction l using List.reverseRecOn generalizing i with
  | nil => rw [denomList_nil, coe_one, one_mul]; rfl
  | append_singleton l e ih =>
    rw [denomList_append,denomList_cons,denomList_nil,mul_one,mul_comm _ (bn 1 e),
      coe_mul,mul_assoc,List.length_append, List.length_singleton, ← add_assoc,bin_step,step,
      show i+l.length+1 = i+1+l.length by omega, ih, ih]
    simp only [iter,List.foldl_append]
    rfl

theorem pole_degree (l : List ℕ) : (denomList l).natDegree ≤ l.length := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [denomList_cons,List.length_cons,add_comm]
    exact natDegree_mul_le.trans (Nat.add_le_add (lead_bn e).bound ih)
end Persist.Horizon.Audit
