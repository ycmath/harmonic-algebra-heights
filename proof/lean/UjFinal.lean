import UjFill

/-! Allocation for every grade in the desired band. The count n can
always be chosen as the same positive `bundles h k`. -/
namespace Persist.Horizon.Range
variable [zoom : Stretch]
set_option maxHeartbeats 2000000

theorem allocate (h k b j : ℕ) (hk : k≤h) (hb : b=3 ∨ k=0 ∧ b=1) (hj : band h k j) :
    ∃ t s v N r : ℕ, t≤k ∧ s≤N ∧ v≤N ∧ 0<N ∧
      2*B h k*N+r+(t+(k-t)*A h k)+b=cap h ∧
      j=s*(2*B h k+1)+(N-s)*(2*B h k/A h k+1)+v+r+
        t*(cap h+1)+(k-t)*(cap h/A h k+1) ∧
      2*N*A h k+r+6*k*A h k+8≤cap h := by
  have he := room h k hk
  obtain ⟨t,s,v,r,ht,hs,hv,hl,hi,hc⟩ :=
    he.choose (show b≤3 by omega) (band_low h k j hk hj) (band_high h k j hk hj)
  exact ⟨t,s,v,bundles h k,r,ht,hs,hv,he.pos,hl,hi,hc⟩

/-- In particular the final change can be placed at the capacity index. -/
theorem band_cap (h k : ℕ) (hp : 0<k) : band h k (cap h) := by
  rw [band,if_neg (Nat.ne_of_gt hp)]
  exact ⟨Nat.div_le_self _ _,(Nat.le_mul_of_pos_left _ (Nat.succ_pos k)).trans
    (Nat.le_add_right _ _)⟩

end Persist.Horizon.Range
