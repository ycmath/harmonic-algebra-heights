import JnFanReflect
import JnSwapInsidePersistBase

/-! Reciprocity as a rational identity, independent of the chosen
presentation at either evaluation point. Cancel the fixed denominator
as a polynomial in x before specializing at any removable zero. -/
noncomputable section
namespace Persist.Nested
open GeoJoin Reeve Finset

open scoped Classical
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 170000

open Polynomial
variable {t q : ℂ}

lemma cross {E : GradedSeries} {D N A B : BiPoly}
    (hc : (D:GradedSeries)*E=(N:GradedSeries))
    (ha : (A:GradedSeries)*E=(B:GradedSeries)) (x y : ℂ) :
    ev x y D * ev x y B = ev x y A * ev x y N := by
  rw [←map_mul,←map_mul]
  apply congrArg
  apply Polynomial.coe_injective (Polynomial ℤ)
  rw [Polynomial.coe_mul,Polynomial.coe_mul,←ha,←hc,mul_left_comm]

end Persist.Nested
