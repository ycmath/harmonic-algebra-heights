import ZhPolynomial

/-! The nonnegative numerator in the ordinary series is exactly the
distribution of integer heights in the half-open box. -/
noncomputable section
namespace Persist.Joint.Ordinary
open GeoJoin Finset Polynomial
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

variable {P Q : Body}

def series (P : Body) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (Nat.card (Scene P n):ℤ)

def hstar (P : Body) : Polynomial ℤ :=
  ∑ i : Fin (Fintype.card P.V), C (Nat.card (Box.Base P i.val):ℤ) * X^i.val

lemma binomial_coeff (d n i : ℕ) (hi : i ≤ d) :
    PowerSeries.coeff n (PowerSeries.X^i * (PowerSeries.invOneSubPow ℤ (d+1)).val)
      = ((n+(d-i)).choose d:ℤ) := by
  rw [PowerSeries.coeff_X_pow_mul',PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
    PowerSeries.coeff_mk]
  split
  · rw [show d+(n-i)=n+(d-i) by omega]
  rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]

theorem series_eq (p : Simple P) :
    series P = (hstar P : PowerSeries ℤ) * (PowerSeries.invOneSubPow ℤ (dim P+1)).val := by
  apply PowerSeries.ext
  intro n
  change PowerSeries.coeff n (series P) =
    PowerSeries.coeff n (Polynomial.coeToPowerSeries.ringHom (hstar P)*_)
  rw [series,PowerSeries.coeff_mk,Box.counting p,Nat.cast_sum,hstar,map_sum,sum_mul,map_sum]
  apply sum_congr rfl
  intro i _
  have hi : i.val ≤ dim P := Nat.le_of_lt_succ (i.isLt.trans_eq (Box.vertices_dim p))
  rw [Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_mul,Polynomial.coe_C,
    Polynomial.coe_pow,Polynomial.coe_X,mul_assoc,PowerSeries.coeff_C_mul,binomial_coeff _ _ _ hi,
    Nat.cast_mul]

theorem hstar_eq (p : Simple P) :
    (hstar P : PowerSeries ℤ) = (1-PowerSeries.X)^(dim P+1)*series P := by
  rw [series_eq p,mul_left_comm,←PowerSeries.invOneSubPow_inv_eq_one_sub_pow,
    Units.inv_val,mul_one]

theorem same_hstar (p : Simple P) (q : Simple Q) (hd : dim P=dim Q) (h : Equal P Q) :
    hstar P = hstar Q := by
  have he : series P = series Q := by
    apply PowerSeries.ext
    intro n
    rw [series,series,PowerSeries.coeff_mk,PowerSeries.coeff_mk,h n]
  apply Polynomial.coe_injective ℤ
  rw [hstar_eq p,hstar_eq q,he,hd]

end Persist.Joint.Ordinary
