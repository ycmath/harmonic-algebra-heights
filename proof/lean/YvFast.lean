import YvCount

/-! Run the original coordinate recurrence only on a prefix. One
    factorial division sums the entire trailing unit block. -/
noncomputable section
namespace Persist.Twelve.Read
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

def fastLater : List Shape → ℕ → ℕ → ℕ → ℕ
  | [],u,m,b => Units.batch u m b
  | c::l,u,m,b =>
    if b.testBit 12 then 0 else
    sumTo (fun i => if bill c i ≤ m then
      radix^(bill c i-i) * fastLater l u (m-bill c i) (advance c i b) else 0) (m+1)

theorem fastLater_eq (l : List Shape) (u m b : ℕ) :
    fastLater l u m b = later (l ++ List.replicate u (pure 1)) m b := by
  induction l generalizing m b with
  | nil => rw [List.nil_append,fastLater,Units.batch_eq]
  | cons c l ih =>
    rw [List.cons_append,fastLater,later]
    simp_rw [ih]

end Persist.Twelve.Read
