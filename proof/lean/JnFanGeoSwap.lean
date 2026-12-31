import JnFanGeoBase

/-! A single transposition at each period boundary. -/
noncomputable section
namespace Persist.Fan
open GeoJoin Reeve Finset Extension

open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000

variable {s n : ℕ}

lemma rem_next (d : Data) (i : ℕ) :
    (i+1)%d.M = if i%d.M=d.M-1 then 0 else i%d.M+1 := by
  rw [←Nat.mod_add_mod]
  have hm := d.hm
  have ht := Nat.mod_lt i d.pos
  split
  · rw [show i%d.M+1=d.M by omega, Nat.mod_self]
  exact Nat.mod_eq_of_lt (by omega)

lemma rem_prev (d : Data) (i : ℕ) (hi : i≠0) (h : i%d.M=0) :
    (i-1)%d.M=d.M-1 ∧ i-1≠0 := by
  have he := rem_next d (i-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i),h] at he
  have hr : (i-1)%d.M=d.M-1 := by split at he <;> omega
  refine ⟨hr,fun h0 => ?_⟩
  rw [h0,Nat.zero_mod] at hr
  have := d.hm
  omega

lemma swap_twice (d : Data) (i : ℕ) : swap d.M (swap d.M i)=i := by
  by_cases hi : i=0
  · simp [swap,hi]
  have hm := d.hm
  by_cases h : i%d.M=0
  · obtain ⟨he,hn⟩ := rem_prev d i hi h
    rw [show swap d.M i=i-1 by simp [swap,h,hi]]
    rw [swap,if_neg hn, if_neg (by omega),if_pos he,Nat.sub_add_cancel (by omega)]
  by_cases hv : i%d.M=d.M-1
  · rw [show swap d.M i=i+1 by simp [swap,hi,hv,show d.M-1≠0 by omega]]
    rw [swap,if_neg (by omega), if_pos (by rw [rem_next,if_pos hv]),Nat.add_sub_cancel]
  simp [swap,h,hi,hv]

end Persist.Fan
