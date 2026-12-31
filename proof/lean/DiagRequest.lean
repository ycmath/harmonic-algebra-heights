import LowDiagonal

noncomputable section
namespace Persist.Horizon.Audit.Diagonal
open GeoJoin Harmonic Growth CentralJoin Reader
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 230000

open Finset PowerSeries Book
variable {n m : ℕ} {P Q : Body}

/-- A valid formal request whose *absolute* first change must be
−1 in column n+1, independent of the reference. -/
def narrow (n m : ℕ) : PS := monomial n (q^(n+1-m)*(q-1))

lemma valid (hn : 2 ≤ n) (m : ℕ) : Conforming n (narrow n m) := by
  unfold Conforming
  rw [narrow,cf,coeff_monomial,coeff_monomial,if_neg (by omega),if_neg (by omega)]
  refine ⟨rfl,rfl,fun i _ => ?_⟩
  rw [coeff_monomial]
  split <;> simp [q]

lemma effect (hm : m ≤ n+1) (h : RelativeRows n m P Q (narrow n m)) :
    (∀ i, i<n → row P i = row Q i) ∧ (row P n-row Q n).coeff (n+1) = -1 := by
  have act (i : ℕ) (hi : i≤n) :
      row P i - row Q i =
        q^m * (if i=n then q^(n+1-m)*(q-1) else 0) := by
    rw [RelativeSupport.displacement h i hi,RelativeSupport.convolution]
    have z : (∑ j∈range i,cf j (narrow n m)*row Q (i-j))=0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have := mem_range.mp hk
      rw [narrow,cf,coeff_monomial,if_neg (by omega),zero_mul]
    rw [z,zero_add,narrow,cf,coeff_monomial]
  constructor
  · intro i hi
    rw [←sub_eq_zero,act _ hi.le,if_neg (ne_of_lt hi),mul_zero]
  rw [act n le_rfl,if_pos rfl,← mul_assoc,←pow_add,Nat.add_sub_of_le hm,
    mul_sub,mul_one,←pow_succ,q,Polynomial.coeff_sub,Polynomial.coeff_X_pow,
    Polynomial.coeff_X_pow,if_neg (by omega),if_pos rfl,zero_sub]
end Persist.Horizon.Audit.Diagonal
