import WaRelative

/-! The unshifted correction vanishes at ordinary specialization.
The common generator array also forces its entire first row to vanish.
The coefficient argument only uses the given finite prefix. -/
noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin PowerSeries
set_option maxHeartbeats 2400000

variable {n m : ℕ} {P Q : Body} {p : PS}
namespace RelativeSupport

lemma displacement (h : RelativeRows n m P Q p) (i : ℕ) (hi : i ≤ n) :
    row P i - row Q i = q^m * cf i (grades Q * p) := by
  change cf i (grades P) - cf i (grades Q) = _
  rw [h i hi,targetSeries,mul_add,mul_one,
    mul_left_comm (grades Q) (C _),map_add,cf,coeff_C_mul]
  abel

lemma convolution (Q : Body) (p : PS) (i : ℕ) :
    cf i (grades Q * p) =
    (∑ j ∈ range i, cf j p * row Q (i-j)) + cf i p := by
  rw [mul_comm,cf,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ,Nat.sub_self,(actual_grades Q).at_zero,mul_one]
  rfl

lemma ordinary (hs : Joint.Shared P Q) (h : RelativeRows n m P Q p) (i : ℕ)
    (hi : i ≤ n) : (cf i p).eval 1=0 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have ht := congrArg (Polynomial.eval (1:ℤ)) (displacement h i hi)
    rw [Polynomial.eval_sub,row_mass,row_mass,hs.1 i,sub_self,Polynomial.eval_mul,
        Polynomial.eval_pow,q,Polynomial.eval_X,one_pow,one_mul,convolution,Polynomial.eval_add] at ht
    have hh : Polynomial.eval (1:ℤ) (∑ j ∈ range i, cf j p * row Q (i-j)) = 0 := by
      change Polynomial.evalRingHom (1:ℤ) _ = _
      rw [map_sum]
      apply sum_eq_zero
      intro j hj
      rw [mem_range] at hj
      change Polynomial.eval (1:ℤ) _ = _
      rw [Polynomial.eval_mul,ih j hj (by omega),zero_mul]
    rw [hh,zero_add] at ht
    exact ht.symm

lemma drop_shift (h : RelativeRows n m P Q p) (i : ℕ) (hi : i ≤ n)
    (hr : row P i = row Q i) : cf i (grades Q * p) = 0 := by
  have he := displacement h i hi
  rw [hr,sub_self] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero)

lemma first_equal (hs : Joint.Shared P Q) : row P 1 = row Q 1 := by
  rw [row,row,←Half.row_one,←Half.row_one]
  apply Polynomial.ext
  intro j
  rw [Half.coeff_row,Half.coeff_row,hs.2.2.2.2 1 j (by decide)]

end RelativeSupport

theorem force_zero {n m : ℕ} {P Q : Body} {p : PS} (hn : 1 ≤ n) (hs : Joint.Shared P Q)
    (h : RelativeRows n m P Q p) : Conforming n p := by
  have h0 := RelativeSupport.drop_shift h 0 (Nat.zero_le _) (by rw [row_zero,row_zero])
  rw [RelativeSupport.convolution,sum_range_zero,zero_add] at h0
  have h1 := RelativeSupport.drop_shift h 1 hn (RelativeSupport.first_equal hs)
  rw [RelativeSupport.convolution,sum_range_one,h0,zero_mul,zero_add] at h1
  exact ⟨h0,h1,RelativeSupport.ordinary hs h⟩

end Persist.Horizon.Book
