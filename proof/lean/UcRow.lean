import UaDual

noncomputable section
namespace Persist.Harmonic.Half
open GeoJoin MvPolynomial Face
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 250000

open Polynomial
open Reeve
/- The actual minimal-generator row is a polynomial. -/
def row (P : Body) (n : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range ((PowerSeries.coeff n (grades P)).natDegree+1),
    Polynomial.monomial j (genCount P n j : ℤ)

lemma coeff_row (P : Body) (n j : ℕ) :
    (row P n).coeff j = (genCount P n j : ℤ) := by
  rw [row,Polynomial.finset_sum_coeff]
  by_cases h : j ≤ (PowerSeries.coeff n (grades P)).natDegree
  · simp [Polynomial.coeff_monomial,h]
  have he := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge h)
  rw [Face.actual,Face.rank,Nat.cast_eq_zero] at he
  have hc := genCount_add P n j
  have hh : genCount P n j=0 := by omega
  simp [Polynomial.coeff_monomial,h,hh]

lemma row_one (P : Body) : row P 1 = PowerSeries.coeff 1 (grades P) := by
  apply Polynomial.ext
  intro j
  rw [coeff_row,Face.actual,Profile.unit_height,Face.rank,part_rank]

end Persist.Harmonic.Half
