import JoinFormal

noncomputable section
namespace GeoJoin
open Finset Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
variable {n j k d m L : ℕ}

open Reeve (GradedSeries BiPoly formalDen counts)

namespace RealNumerator

abbrev RSeries := PowerSeries (Polynomial ℝ)
abbrev RPoly := Polynomial (Polynomial ℝ)
def row : Polynomial ℤ →+* Polynomial ℝ := Polynomial.mapRingHom (Int.castRingHom ℝ)
def embed := PowerSeries.map row

def den (a b : Fin m → ℕ) : RSeries :=
  ∏ i, (1 - PowerSeries.C (X ^ b i) * PowerSeries.X ^ a i)

end RealNumerator

end GeoJoin
