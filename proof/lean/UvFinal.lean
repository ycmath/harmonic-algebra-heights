import UvHigh
import UvLow

/-! Turn arithmetic allocations into actual high and low switch lists.
All choices use the designated chain and the same capacity. -/
noncomputable section
namespace Persist.Horizon.Book
variable [zoom : Range.Stretch]
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000

theorem prepare (h k b j ρ : ℕ) (hk : k≤h) (hr : ρ=2 ∨ ρ=3)
    (hb : b=3 ∨ k=0 ∧ b=1) (hj : Range.band h k j) :
    letI := Range.mkScale h k ρ hk hr
    ∃ (a : List ℕ) (x : List Switch) (n i : ℕ),
      a.length=k ∧ (∀ u∈a, 0<u) ∧ x≠[] ∧ Front (lowProduct x) n i ∧
      n+a.sum+b=Range.cap h ∧ j=i+(a.map (highExp (Range.cap h))).sum ∧
      Safe (3*Range.A h k) (Range.B h k) (a.map (high (Range.cap h) ρ) ++ x) ∧
      budget (a.map (high (Range.cap h) ρ) ++ x)+8≤Range.cap h := by
  letI := Range.mkScale h k ρ hk hr
  obtain ⟨t,s,v,N,r,ht,hs,hv,hN,he,hj',hc⟩ := Range.allocate h k b j hk hb hj
  have ha : chain (Range.A h k) := by
    change Range.A h k ∈ Range.coins h k ρ
    simp [Range.coins]
  have hρ : chain ρ := by
    change ρ ∈ Range.coins h k ρ
    simp [Range.coins]
  have hρa : chain (ρ*Range.A h k) := by
    change ρ*Range.A h k ∈ Range.coins h k ρ
    simp [Range.coins]
  have hB : chain (Range.B h k) := by
    change Range.B h k ∈ Range.coins h k ρ
    simp [Range.coins]
  have h2B : chain (2*Range.B h k) := by
    change 2*Range.B h k ∈ Range.coins h k ρ
    simp [Range.coins]
  have hl : chain L := by
    change Range.cap h ∈ Range.coins h k ρ
    simp [Range.coins]
  have hb3 : 3 ≤ Range.B h k := by
    have := Nat.le_of_dvd (Range.B_pos h k) (Range.six_B h k)
    omega
  have hbl : 2*Range.B h k+2 < Range.cap h := by
    have hm := Nat.le_mul_of_pos_right (10*Range.B h k) (Range.B_pos h k)
    have hw := Range.cap_wide h k
    omega
  have lowOK := Assembly.lows ha hB h2B hl (Range.A_dvd_B h k hk) hb3 hbl N s v r hs hv
  have hp := Nat.mul_pos (show 0 < 2*Range.B h k by omega) hN
  obtain ⟨x,hx,hf,hxs,hxc⟩ := lowOK.positive (Nat.add_pos_left hp _)
  obtain ⟨a,hlen,hpos,hsum,hexp,has,hac⟩ :=
    Assembly.highs ha hρ hρa hl (by omega) (show Range.B h k ≤ Range.cap h by omega) k t ht
  refine ⟨a,x,_,_,hlen,hpos,hx,hf,?_,?_,safe_app.mpr ⟨has,hxs⟩,?_⟩
  · rwa [hsum]
  · change _ = _ + (a.map (highExp L)).sum
    rw [hexp]
    rw [add_assoc _ (t*(Range.cap h+1))] at hj'
    exact hj'
  rw [budget_append]
  change budget (a.map (high L ρ)) + budget x + 8 ≤ Range.cap h
  omega

end Persist.Horizon.Book
