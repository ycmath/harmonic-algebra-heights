import DcBox
import RaSupply

/-! Extract the top candidate coefficient without enumerating the finite box.
Both terms have transverse exponents at their unique maximum. -/
noncomputable section
namespace Persist.CentralJoin.Seed.Periods
open GeoJoin Reeve Polynomial Finset Partners
open scoped Classical
set_option maxHeartbeats 1500000

open Growth.LayerTop
lemma shifted_coeff {I : Type} [Fintype I] (A : Levels I) (z : I) (d m n : ℕ)
    (hz : ∀ u, A.ord z ≤ A.ord u → u = z) (hn : d + A.ord z ≤ n) :
    (term d m * Growth.flip A.finiteNumerator).coeff n =
      if n = d + A.ord z then X^(m+A.cost z) else 0 := by
  rw [flip_finite,mul_sum,finset_sum_coeff,Fintype.sum_eq_single z,term_mul,term,coeff_C_mul_X_pow]
  intro u hu
  rw [term_mul,term,coeff_C_mul_X_pow,if_neg]
  exact fun he => hu (hz u (by omega))

lemma plain_coeff {I : Type} [Fintype I] (A : Levels I) (z : I) (n : ℕ)
    (hz : ∀ u, A.ord z ≤ A.ord u → u = z) (hn : A.ord z ≤ n) :
    (Growth.flip A.finiteNumerator).coeff n =
      if n = A.ord z then X^(A.cost z) else 0 := by
  simpa only [term,pow_zero,map_one,one_mul,zero_add] using
    shifted_coeff A z 0 0 n hz (by omega)

end Persist.CentralJoin.Seed.Periods
