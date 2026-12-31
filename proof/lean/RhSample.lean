import RhProduct

/-! A complex finite sample gives a real homogeneous apolar form.
Divide by a specified nonzero moment before taking real parts. This
preserves the chosen coefficient even when the sample is purely imaginary. -/
noncomputable section
namespace Persist.Harmonic
open GeoJoin GeoJoin.Lift MvPolynomial Finset
open scoped Classical
set_option maxHeartbeats 2100000

namespace Extract
variable {P : Body} {n j : ℕ}

theorem fac_ne (b : P.A →₀ ℕ) : Moments.fac b ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (b i).factorial_pos.ne'

end Extract

end Persist.Harmonic
