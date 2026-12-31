import PersBase

/-! Specialization of a polynomial clearing relation on the closed q-circle. -/
noncomputable section
namespace Persist
open Reeve Finset
open scoped Classical
set_option maxHeartbeats 1400000

def HasRows (E : GradedSeries) : Prop :=
  ∀ t q : ℂ, ‖q‖=1 → ‖t‖<1 → Summable (fun i => qe q (PowerSeries.coeff i E) * t^i)

theorem poly_sum (p : BiPoly) (t q : ℂ) :
    HasSum (fun n => qe q (PowerSeries.coeff n (p : GradedSeries))*t^n) (ev t q p) := by
  change HasSum _ (p.eval₂ (qe q) t)
  rw [Polynomial.eval₂_eq_sum,Polynomial.sum]
  simp only [Polynomial.coeff_coe]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  rw [Polynomial.notMem_support_iff.mp hn, map_zero, zero_mul]

theorem rows_clear {E : GradedSeries} (hE : HasRows E) {D N : BiPoly}
    (he : (D : GradedSeries) * E = (N : GradedSeries)) {t q : ℂ} (hq : ‖q‖=1) (ht : ‖t‖<1) :
    ev t q D * (∑' i, qe q (PowerSeries.coeff i E) * t^i) = ev t q N := by
  let a := fun n => qe q (PowerSeries.coeff n (D : GradedSeries))*t^n
  let b := fun n => qe q (PowerSeries.coeff n E)*t^n
  have ha : HasSum a (ev t q D) := poly_sum D t q
  have hb : Summable b := hE t q hq ht
  have h : Summable (fun p : ℕ × ℕ => a p.1 * b p.2) :=
    summable_mul_of_summable_norm ha.summable.norm hb.norm
  have hs := summable_sum_mul_antidiagonal_of_summable_mul h
  have hh : HasSum (fun n => ∑ p ∈ antidiagonal n, a p.1 * b p.2) (ev t q D * ∑' i, b i) := by
    rw [hs.hasSum_iff,←ha.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hb h,ha.tsum_eq]
  refine HasSum.unique hh ((poly_sum N t q).congr_fun ?_)
  intro i
  dsimp [a,b]
  rw [←he,PowerSeries.coeff_mul,map_sum,sum_mul]
  refine sum_congr rfl ?_
  intro p hp
  rw [map_mul,←mem_antidiagonal.mp hp,pow_add]
  ac_rfl
end Persist
