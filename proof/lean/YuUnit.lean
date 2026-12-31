import YmInput
import ZmCost

noncomputable section
namespace Persist.Twelve
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000
namespace Read

def flat (s : Bool) (u m : ℕ) :=
  sumTo (fun i => Joint.Code.mult u i * radix^i * front s [] (m-i)) (m+1)

lemma flat_value (s : Bool) (u m : ℕ) :
    flat s u m = ∑ i ∈ range (m+1), u.multichoose i * radix^i * front s [] (m-i) := by
  simp only [flat,sumTo_eq,Joint.Code.mult_eq]

lemma flat_step (s : Bool) (u m : ℕ) :
    flat s (u+1) (m+1) = flat s u (m+1) + radix * flat s (u+1) m := by
  rw [flat_value,flat_value,flat_value,sum_range_succ',sum_range_succ'
    (fun i => u.multichoose i*radix^i*front s [] (m+1-i)),mul_sum,
    add_right_comm _ (_ * _ * _),←sum_add_distrib]
  simp only [Nat.multichoose_zero_right]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.multichoose_succ_succ,pow_succ,Nat.add_sub_add_right]
  ring

lemma peel (s : Bool) (l : List Shape) (m : ℕ) :
    front s (pure 1 :: l) m =
      ∑ i∈range (m+1),radix^i * front s l (m-i) := by
  rw [front,sumTo_eq]
  apply sum_congr rfl
  intro i hi
  rw [pure_cost,one_mul,if_pos (Nat.le_of_lt_succ (mem_range.mp hi))]

lemma flat_exact (s : Bool) (u m : ℕ) :
    flat s u m=front s (List.replicate u (pure 1)) m := by
  induction u generalizing m with
  | zero =>
    rw [flat_value,sum_range_succ']
    simp
  | succ u ihu =>
    induction m with
    | zero =>
      rw [List.replicate_succ,peel,flat_value]
      simpa [flat_value] using (ihu 0)
    | succ m ihm =>
      rw [flat_step,ihu,ihm,List.replicate_succ,peel,peel,sum_range_succ'
         (fun i => radix^i * front s (List.replicate u (pure 1)) (m+1-i)),mul_sum,add_comm]
      simp only [Nat.sub_zero,pow_zero,one_mul]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [pow_succ',mul_assoc,Nat.add_sub_add_right]

end Read

end Persist.Twelve
