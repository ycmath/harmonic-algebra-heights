import UvFinal
import UwStage

noncomputable section
namespace Persist.Horizon.Book
variable [zoom : Range.Stretch]
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open PowerSeries

open Range

theorem power_move (h k r j : ℕ) (hk : k ≤ h) (hr : r=2 ∨ r=3) (g : target h k j) :
    (-(r:Pol))^k * move j ∈ window h k := by
  letI := mkScale h k r hk hr
  obtain ⟨a,x,n,i,ha,hpos,hx,hf,hn,hj,hs,hb⟩ :=
    prepare h k 3 j r hk hr (Or.inl rfl) g.band_in
  have hr' : 2≤r := by omega
  let z := cap h-8-budget (a.map (high (cap h) r) ++ x)
  let w := fill z
  have hu : 1 ≤ 3*A h k := by have := A_big h k; omega
  have hv : pulse (cap h) r a x w ∈ stage h k :=
    compose_mem hs hu hb
  refine ⟨_,hv,pulse_mass _ _ _ _ _ hx,g.prepared ha hn hj hr' hpos x hf z,?_,?_⟩
  · rw [←ha];exact pulse_off (cap_pos h) hr' hpos x w
  rw [←ha]
  exact pulse_move (cap_pos h) hr' hpos hf hn hj w

theorem unit_move {h k j : ℕ} (hk : k ≤ h) (g : target h k j) :
    move j ∈ window h k := by
  refine bezout _ k _ ?_ ?_
  · simpa using power_move h k 2 j hk (Or.inl rfl) g
  · simpa using power_move h k 3 j hk (Or.inr rfl) g

theorem unit_tail (h j : ℕ) (lo : cap h/6 ≤ j) (hi : j ≤ cap h-1) :
    q ^ (cap h+j) ∈ TailChanges (stage h 0) := by
  have hr : 2=2 ∨ 2=3 := Or.inl rfl
  letI := mkScale h 0 2 (Nat.zero_le _) hr
  obtain ⟨a,x,n,i,ha,_,hx,hf,hn,hj,hs,hb⟩ :=
    prepare h 0 1 j 2 (Nat.zero_le _) hr (Or.inr ⟨rfl,rfl⟩)
      (by simp [band,lo,hi])
  have ea := List.length_eq_zero_iff.mp ha
  subst a
  simp only [List.sum_nil, List.map_nil,Nat.add_zero] at hn hj
  subst i
  let v := cap h-8-budget x
  have hu : 1 ≤ 3*A h 0 := by have := A_big h 0;omega
  have hv : pulse (cap h) 2 [] x (fill v) ∈ stage h 0 := compose_mem hs hu hb
  refine ⟨_,hv,pulse_mass _ _ _ _ _ hx,pulse_tail _ _ hf hn v,?_⟩
  intro j hj h₁
  rw [show j=1 by omega]
  exact pulse_early (cap_pos _) le_rfl hf hn _

end Persist.Horizon.Book
