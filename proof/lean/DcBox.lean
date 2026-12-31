import PersTriangleSeries

/-! Transverse periods, on any set of additional indices.
A single coordinate increases both the cost and the grade by fixed amounts.
The argument works over the original levels, before any specialization. -/
noncomputable section
namespace Persist.CentralJoin.Seed.Periods
open Reeve Polynomial Finset Partners
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

variable {I J : Type} {r : ℕ}

lemma reindex (A : Levels I) (f : J → I) (hf : Function.Injective f)
    (hs : Function.Surjective f) :
    (A.restrict f hf).gen = A.gen := by
  ext1 n
  have he : ((A.restrict f hf).bag n).image f = A.bag n := by
    ext x
    rw [mem_image,Levels.mem_bag]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (Levels.mem_bag (A.restrict f hf) n y).mp hy
    · intro h
      obtain ⟨y,rfl⟩ := hs x
      exact ⟨y,(Levels.mem_bag _ _ _).mpr h,rfl⟩
  rw [Levels.gen,Levels.gen,PowerSeries.coeff_mk,PowerSeries.coeff_mk,
    Levels.row,Levels.row,←he,sum_image hf.injOn]
  rfl

variable {L : ℕ}

end Persist.CentralJoin.Seed.Periods
