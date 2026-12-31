import ReeveFormalBase

/-!
Sets of binomial presentation lengths.
-/
noncomputable section
namespace Reeve
open Finset
open scoped Classical BigOperators
set_option maxHeartbeats 1400000

/-- Binomial counts that allow an arbitrary signed integral numerator. -/
def counts (A : GradedSeries) : Set ℕ :=
  {n | ∃ a b : Fin n → ℕ, (∀ i, 0 < a i + b i) ∧ ∃ P : BiPoly, formalDen a b * A = P}

end Reeve
