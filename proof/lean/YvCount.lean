import YrFold
import YvRoom

/-! The suffix of unit variables has a single binomial count. At index
    i of the first variable, the remaining budget drops exactly by i. -/
noncomputable section
namespace Persist.Twelve.Read.Units
open Finset
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 210000

lemma hockey (r u : ℕ) :
    (∑ i ∈ range (r+1), (r-i+u).choose u)=(r+(u+1)).choose (u+1) := by
  have h := sum_range_reflect (fun i => (i+u).choose u) (r+1)
  rw [Nat.add_sub_cancel,Nat.sum_range_add_choose] at h
  exact h

theorem count (u m b : ℕ) :
    later (List.replicate u (pure 1)) m b =
      if b.testBit 12 then 0 else (room m b+u).choose u := by
  induction u generalizing m b with
  | zero => simp [later]
  | succ u ih =>
    rw [List.replicate_succ,later]
    split
    · rfl
    next hb =>
      rw [sumTo_eq]
      have hm := room_le m b
      let r := room m b
      calc
        _ = ∑ i ∈ range (m+1), if i ≤ r then (r-i+u).choose u else 0 := by
          apply sum_congr rfl
          intro i hi
          have ha := Nat.le_of_lt_succ (mem_range.mp hi)
          rw [pure_cost,one_mul,if_pos ha,Nat.sub_self,pow_zero,one_mul,ih]
          by_cases hl : i ≤ r
          · rw [if_neg ((keep m b i hb ha).mpr hl),remaining m b i hb hl,if_pos hl]
          have hh : (advance (pure 1) i b).testBit 12=true :=
            not_not.mp (fun e => hl ((keep m b i hb ha).mp e))
          rw [if_pos hh,if_neg hl]
        _ = _ := by
          have h : (range (m+1)).filter (fun i => i ≤ r) = range (r+1) := by
            ext i
            rw [mem_filter,mem_range,mem_range]
            unfold r
            omega
          rw [←sum_filter,h,hockey]

def batch (u m b : ℕ) : ℕ :=
  if b.testBit 12 then 0 else (room m b+1).ascFactorial u / u.factorial

theorem batch_eq (u m b : ℕ) : batch u m b=later (List.replicate u (pure 1)) m b := by
  rw [count,batch,Nat.choose_eq_asc_factorial_div_factorial]

end Persist.Twelve.Read.Units
