import GradedCore
import RaSupply
import RjReciprocal
import RfGeneration
import RuFresh

/- Quotient by the span of all products of two positive-height pieces.
   Heights and polynomial degrees are kept separate throughout. -/
noncomputable section
namespace Persist.Harmonic
open GeoJoin Layers
open scoped Classical
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000

def old (P : Body) (N J : ℕ) : Submodule ℝ (Form P) :=
  Submodule.span ℝ (productsAt P N J)

def genCount (P : Body) (N J : ℕ) : ℕ :=
  Module.finrank ℝ (↥(part P N J) ⧸ (old P N J).submoduleOf (part P N J))

variable {P : Body} {N J : ℕ}

theorem old_le (P : Body) (N J : ℕ) : old P N J ≤ part P N J := by
  apply Submodule.span_le.mpr
  rintro _ ⟨n,m,j,k,_,_,rfl,rfl,F,hF,G,hG,rfl⟩
  exact part_mul hF hG

theorem genCount_add (P : Body) (N J : ℕ) :
    genCount P N J + Module.finrank ℝ (old P N J) = Module.finrank ℝ (part P N J) := by
  haveI := part_finite P N J
  have h := ((old P N J).submoduleOf (part P N J)).finrank_quotient_add_finrank
  rw [(Submodule.submoduleOfEquivOfLe (old_le P N J)).finrank_eq] at h
  exact h

end Persist.Harmonic
