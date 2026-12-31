import Mathlib

/-!
Power series in T with coefficients in ℤ[Q]. The finite row enumerator
has each integer coefficient equal to the actual graded dimension under
the all-degrees theorem, with no truncation in either variable.
-/
noncomputable section
namespace Reeve
open Finset
open scoped Classical BigOperators
set_option maxHeartbeats 1200000

abbrev GradedSeries := PowerSeries (Polynomial ℤ)
abbrev BiPoly := Polynomial (Polynomial ℤ)

/-- Here the power-series variable is T and the coefficient variable is Q. -/
def binomialFactor (a b : ℕ) : GradedSeries :=
  1 - PowerSeries.C (Polynomial.X^b) * PowerSeries.X^a

def formalDen {n : ℕ} (a b : Fin n → ℕ) : GradedSeries :=
  ∏ i, binomialFactor (a i) (b i)

namespace Formal

def atQ (Q : ℝ) : Polynomial ℤ →+* ℝ :=
  Polynomial.eval₂RingHom (Int.castRingHom ℝ) Q

@[simp] theorem atQ_X (Q : ℝ) : atQ Q Polynomial.X = Q := by
  change Polynomial.eval₂ (Int.castRingHom ℝ) Q Polynomial.X = Q
  exact Polynomial.eval₂_X ..

end Formal
end Reeve
