import RwBoundary

/- The new harmonic generators form an exact periodic array beyond
the first complete block. No Hilbert series is used in place of the
dimension of the quotient by the actual multiplication images. -/
noncomputable section
namespace Persist.Harmonic.Profile
open GeoJoin Finset Layers

open scoped Classical
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 230000


theorem addition {P : Body} {n j : ℕ} {ι : Type} [Fintype ι] (v : ι → Form P)
    (h : part P n j = old P n j ⊔ Submodule.span ℝ (Set.range v))
    (hsep : Disjoint (old P n j) (Submodule.span ℝ (Set.range v)))
    (hl : LinearIndependent ℝ v) :
    genCount P n j = Nat.card ι := by
  haveI := part_finite P n j
  haveI : Module.Finite ℝ (old P n j) :=
    Module.Finite.of_injective (Submodule.inclusion (old_le P n j))
      (Submodule.inclusion_injective _)
  have hs : Submodule.span ℝ (Set.range v) ≤ part P n j := by
    rw [h];exact le_sup_right
  haveI : Module.Finite ℝ (Submodule.span ℝ (Set.range v)) :=
    Module.Finite.of_injective (Submodule.inclusion hs) (Submodule.inclusion_injective _)
  have hf := genCount_add P n j
  have he := (old P n j).finrank_sup_add_finrank_inf_eq (Submodule.span ℝ (Set.range v))
  rw [←h,hsep.eq_bot,finrank_bot,finrank_span_eq_card hl] at he
  rw [Nat.card_eq_fintype_card]
  omega

end Persist.Harmonic.Profile
