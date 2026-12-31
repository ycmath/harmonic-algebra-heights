import UfFinal
import UgQuot
import UhTrade

/-! Public consequences for the actual product quotient. The first row
uses all admissible labels. Above it, translation in grade by L exactly
tracks translation in height by one, even when a surplus is possible. -/
noncomputable section
namespace Persist.Horizon
open GeoJoin Harmonic Finset Growth CentralJoin Polynomial
open scoped Classical
variable [sc : Scale]
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000

namespace Factors
variable (t : Data)

theorem actual_first (s : Bool) (j : ℕ) :
    genCount (body t s) 1 j=Nat.card (Labels t s 1 j) := by
  apply Int.ofNat_inj.mp
  rw [←Half.coeff_row,Half.row_one,counted t s]

theorem actual_R (n j : ℕ) (hn : 2≤n) :
    genCount (body t false) n j=0 := by
  rw [counted_gen,none_R t n j hn]

theorem actual_T (n j : ℕ) (hn : 2≤n) :
    genCount (body t true) n j = Nat.card {u : Reg t → ℕ //
      pay (coin t true) u < L ∧ j+1+pay (coin t true) u = L*n+size u} := by
  rw [counted_gen,T_tail t n j hn]

theorem shift (n k j : ℕ) (hn : 2≤n) :
    genCount (body t true) (n+k) (j+L*k)=genCount (body t true) n j := by
  rw [actual_T t _ _ (by omega),actual_T t _ _ hn]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro v
  rw [Nat.mul_add]
  omega

theorem earlier (n k j : ℕ) (hn : 2≤n) (hj : j<L*k) :
    genCount (body t true) (n+k) j=0 := by
  rw [actual_T t _ _ (by omega)]
  apply Nat.card_eq_zero.mpr
  left
  refine ⟨fun v => ?_⟩
  obtain ⟨v,hp,he⟩ := v
  rw [Nat.mul_add] at he
  have := Nat.le_mul_of_pos_right L (by omega : 0<n)
  omega

theorem tail_rows (s : Bool) (n k : ℕ) (hn : 2≤n) :
    Half.row (body t s) (n+k) = X^(L*k) * Half.row (body t s) n := by
  apply Polynomial.ext
  intro j
  rw [Half.coeff_row,Polynomial.coeff_X_pow_mul']
  cases s with
  | false =>
    rw [actual_R t _ _ (by omega),Half.coeff_row,actual_R t _ _ hn,Nat.cast_zero,ite_self]
  | true =>
    by_cases h : L*k≤j
    · rw [if_pos h,Half.coeff_row,←shift t n k (j-L*k) hn,Nat.sub_add_cancel h]
    rw [if_neg h,earlier t n k j hn (lt_of_not_ge h),Nat.cast_zero]

end Factors

theorem Match.ordinary (t : Data) :
    Joint.Ordinary.polynomial (body t true) = Joint.Ordinary.polynomial (body t false) ∧
    Joint.Ordinary.hstar (body t true) = Joint.Ordinary.hstar (body t false) := by
  have p := Geometry.simple t true
  have q := Geometry.simple t false
  exact ⟨Joint.Ordinary.same_polynomial p q (Match.trade t),
    Joint.Ordinary.same_hstar p q (by rw [Geometry.dimension,Geometry.dimension]) (Match.trade t)⟩

end Persist.Horizon
