import PersFactors
import PersGcdResultant

/-!
Real denominator counts of an actual body. A missing presentation
contributes no contender to the minimum, which will always be attained
for the examples considered here.
-/
noncomputable section
namespace Persist
open GeoJoin Reeve Polynomial RealNumerator
open scoped Classical
set_option maxHeartbeats 1900000

def grades (P : Body) : GradedSeries := Classical.choose (models_exist P)

theorem actual_grades (P : Body) : Models P (grades P) := Classical.choose_spec (models_exist P)

theorem actual_coeff (P : Body) (n L : ℕ) :
    (PowerSeries.coeff n (grades P)).coeff L =
      ((Module.finrank ℝ (realEvaluation P n L) -
        if L=0 then 0 else Module.finrank ℝ (realEvaluation P n (L-1))) : ℕ) :=
  actual_grades P n L

variable {P Q : Body} {E : GradedSeries} {m n k : ℕ} {K N : BiPoly}

end Persist
