import JnFanGeoSwap
import JpRegular

/- Supporting definitions for real polynomial presentations. -/
noncomputable section
namespace Persist.Referee
open GeoJoin Reeve Finset Polynomial RealNumerator
open scoped Classical
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 175000

/-- Existential quantification over arbitrary lengths, all allowed exponents,
    and a real polynomial numerator. -/
def SomeNonnegative (E : GradedSeries) : Prop :=
  ∃ (n : ℕ) (x y : Fin n → ℕ) (A : RPoly), (∀ i, 0 < x i + y i) ∧
    den x y * embed E = (A:RSeries) ∧ ∀ i k, 0 ≤ (A.coeff i).coeff k

end Persist.Referee
