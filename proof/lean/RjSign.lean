import RaColumns
import Referee

/-! The obstruction forces mixed signs in the *highest q row* of
every integral polynomial presentation. In fact a whole band of rows
sums to zero at t=1. No binomial assumption is used in this argument.
For binomial denominators the existing integral-descent theorem then
allows arbitrary real numerators and pure q factors. -/
noncomputable section
namespace Persist.Growth
open GeoJoin Polynomial Reeve
open scoped Classical
set_option maxHeartbeats 2200000

namespace Sign

variable {P : Body} [Nonempty P.V] {s : Bool} {F : GradedSeries} {N D : BiPoly}

theorem map_poly (A : BiPoly) :
    PowerSeries.map atOne (A : GradedSeries) = (A.map atOne : PowerSeries ℤ) := by
  ext j
  rw [PowerSeries.coeff_map,coeff_coe,coeff_coe,coeff_map]

theorem one_sub_X_degree : (1-X : ℤ[X]).natDegree = 1 := by
  rw [natDegree_sub_eq_right_of_natDegree_lt (by simp),natDegree_X]

theorem one_sub_X_ne : (1-X : ℤ[X]) ≠ 0 :=
  ne_zero_of_natDegree_gt (by rw [one_sub_X_degree]; exact Nat.zero_lt_one)

theorem specialize_clear (h : SceneSeries s P F) {B A : BiPoly}
    (he : (B : GradedSeries) * columns P F = (A : GradedSeries)) :
    B.map atOne = A.map atOne * (1-X)^dim P := by
  have hg := congrArg (PowerSeries.map atOne) he
  rw [map_mul,map_poly,map_poly,h.specialize] at hg
  apply Polynomial.coe_inj.mp
  rw [coe_mul,coe_pow,coe_sub,coe_one,coe_X,←hg,mul_assoc,
    ←PowerSeries.invOneSubPow_inv_eq_one_sub_pow,Units.val_inv,mul_one]

end Sign

open GeoJoin.RealNumerator

end Persist.Growth
