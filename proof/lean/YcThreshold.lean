import YcGeometry

noncomputable section
namespace Persist.Twelve.Geometry.Dual.Frame
open GeoJoin Finset CentralJoin
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

variable {P : Body} (p : Frame P)

include p in
theorem zero : inside P 1 0 := by
  rw [p.inside_iff]
  intro i
  simp

include p in
theorem threshold (o : Bool) (h : ℝ) (x : Pt P) :
    Cap.reach P o h x ↔ ∃ m : ℕ, Cap.mode o (h-(m:ℝ)) ∧ inside P m x := by
  haveI := p.ne
  constructor
  · intro hx
    have h₀ : Cap.mode o h := by
      obtain ⟨c,hc,rfl,_⟩ := hx
      cases o
      · exact sum_nonneg fun i _ => hc i
      exact sum_pos (fun i _ => hc i) univ_nonempty
    have hw := (p.reaches o h x).mp hx
    let A := insert (0:ℤ) (univ.image (fun i => p.f i x))
    have ha : A.Nonempty := ⟨0,mem_insert_self ..⟩
    let z := A.max' ha
    have hz : 0 ≤ z := le_max' _ _ (mem_insert_self ..)
    have ht : Cap.mode o (h-(z:ℝ)) := by
      have hm : z ∈ A := max'_mem _ _
      rcases mem_insert.mp hm with e|he
      · simpa [e] using h₀
      obtain ⟨i,_,e⟩ := mem_image.mp he
      rw [←e]
      exact hw i
    refine ⟨z.toNat,?_,(p.inside_iff _ _).mpr ?_⟩
    · rw [show (z.toNat:ℝ)=(z:ℝ) by exact_mod_cast (Int.toNat_of_nonneg hz)]
      exact ht
    intro i
    rw [Int.toNat_of_nonneg hz]
    exact le_max' A _ (mem_insert_of_mem (mem_image_of_mem (fun j => p.f j x) (mem_univ i)))
  rintro ⟨m,hm,hi⟩
  refine (p.reaches o h x).mpr fun i => Seed.mode_bound o h _ _ ((p.inside_iff _ _).mp hi i) ?_
  simpa using hm

include p in
theorem quant (hi : idp P) : Quant P := ⟨p.simple,hi,p.zero,p.threshold⟩

end Persist.Twelve.Geometry.Dual.Frame
