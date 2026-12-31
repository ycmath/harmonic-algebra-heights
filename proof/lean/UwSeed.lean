import UpCells
import UtFinal
import UwUnit

noncomputable section
namespace Persist.Horizon.Book
variable [zoom : Range.Stretch]
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open PowerSeries

open Range

def initial (h : ℕ) : Trace := entry (cap h) (fill (cap h-8))

omit zoom in
theorem fill_fits (n M B : ℕ) (hm : 1≤M) : Fits M B (fill n) := by
  intro x hx
  obtain ⟨_,eq⟩ := List.mem_replicate.mp hx
  subst x
  exact ⟨one_pos,hm,Or.inl rfl⟩

theorem initial_mem (h : ℕ) : initial h ∈ stage h 0 := by
  letI := mkScale h 0 2 (Nat.zero_le h) (Or.inl rfl)
  have hh : 1 ≤ 3*A h 0 := by have := A_pos h 0;omega
  refine Seed ?_ (fill_fits _ _ _ hh)
  refine ⟨inferInstance,rfl,?_,?_⟩
  · rw [price_fill]
    change cap h-8+8=cap h
    exact Nat.sub_add_cancel (le_trans (by decide : 8 ≤ 12) (cap_big h))
  intro x hx
  exact (all_fill (B:=1) _ hh x hx).1

lemma initial_correctible (h : ℕ) :
    cf 1 (initial h).2.2 ∈ window h 0 := by
  have hh := cap_big h
  change coeffSignal (cap h) 1 (fill (cap h-8)) ∈ window h 0
  apply span_moves _ (cap h/6) (cap h-3)
  · intro j hl hu
    exact unit_move (Nat.zero_le h) (by simp [target,hl];omega)
  · exact vanishes _ _ _
  rintro j (hj|hj)
  · exact bottom (cap_pos _) le_rfl one_pos (fill_fits _ _ _ (by decide)) le_rfl hj
  exact base_top (by omega)

theorem first_rows (h : ℕ) :
    ∃ t ∈ stage h 0, t.1=1 ∧ t.2.1=0 ∧ silent 1 t := by
  obtain ⟨x,hx,e,eb,_,eq⟩ := initial_correctible h
  have qx : cf 1 x.2.2 = cf 1 (initial h).2.2 := by simpa using eq
  have ub : TailBand (cap h) ((initial h).2.1 - x.2.1) := by
    intro j hj
    rw [Polynomial.coeff_sub]
    have l : TailBand (cap h) (initial h).2.1 := base_band _ (cap_big _)
    rw [l _ hj,eb.1 j hj,sub_zero]
  have c := span_tail (TailChanges (stage h 0)) _ _ (unit_tail h) (cap_big h) ub
  obtain ⟨y,hy,ey,ety,es⟩ := c
  refine ⟨initial h-x-y,(stage h 0).sub_mem ((stage h 0).sub_mem (initial_mem _) hx) hy,
    ?_,?_,?_⟩
  · change (1:ℤ)-x.1-y.1=1
    rw [e,ey,sub_zero,sub_zero]
  · change (initial h).2.1 - x.2.1 - y.2.1=0
    rw [ety,sub_self]
  intro j hj ht
  have ej := es j hj ht
  change cf j ((initial h).2.2-x.2.2-y.2.2)=0
  rw [map_sub,ej,sub_zero,map_sub,show j=1 by omega,qx,sub_self]

end Persist.Horizon.Book
