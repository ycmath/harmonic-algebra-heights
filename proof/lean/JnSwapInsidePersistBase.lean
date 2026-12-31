import JnReciprocityBase
import StFacesCenter
import Mathlib.Algebra.Polynomial.Reverse

/-! Reciprocity forces the numerator zero locus to be stable under
inversion, even at points of the denominator divisor. This avoids dividing
at a pole. Clear on regular points, then use a polynomial identity. -/
noncomputable section
namespace Persist.Exchange
open GeoJoin Reeve Persist.Extension Finset Polynomial
open scoped Classical
set_option maxHeartbeats 2100000

variable {P : Body} {D N : BiPoly} {r s n m a b : ℕ} {t q : ℂ}

lemma flipped (N : BiPoly) (t q : ℂ) (ht : t ≠ 0) :
    (N.reverse.map (qe q)).eval t = ev t⁻¹ q N * t^N.natDegree := by
  letI : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht)
  have hh := eval₂_reverse_mul_pow (qe q) t⁻¹ N
  rw [invOf_eq_inv,inv_inv,inv_pow,←div_eq_mul_inv] at hh
  rw [eval_map]
  exact (div_eq_iff (pow_ne_zero _ ht)).mp hh

end Persist.Exchange
