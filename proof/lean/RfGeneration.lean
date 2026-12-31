import RhRank
import RhSample
import RuPieces

/- Classify finite generation, not merely that of a monomial shadow.
The positive direction builds polynomials in a fixed finite subalgebra
with one leading word for every admissible label. -/
noncomputable section
namespace Persist.Harmonic
open GeoJoin MvPolynomial Finset Layers


open scoped Classical
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 230000

def strip (P : Body) (T : Subalgebra ℝ (Big P)) (n : ℕ) : Submodule ℝ (Form P) where
  carrier := {F | Polynomial.monomial n F ∈ T}
  zero_mem' := by simp
  add_mem' ha hb := by rw [Set.mem_setOf_eq,map_add];exact T.add_mem ha hb
  smul_mem' c _ h := by rw [Set.mem_setOf_eq,← Polynomial.smul_monomial];exact T.smul_mem h c

namespace Frame


end Frame

end Persist.Harmonic
