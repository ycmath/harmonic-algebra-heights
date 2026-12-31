import RgPeriodic

/- Classification in all positive heights, including the exceptional
   one-tip case. Height zero consists of scalars, outside H₊. -/
noncomputable section
namespace Persist.Harmonic.Profile
open GeoJoin Layers
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000

theorem unit_height (P : Body) (j : ℕ) :
    genCount P 1 j = rankJump P (inside P 1) j := by
  have h := genCount_add P 1 j
  rw [old,one_products_empty,Submodule.span_empty,finrank_bot,add_zero,part_rank] at h
  exact h

end Persist.Harmonic.Profile
