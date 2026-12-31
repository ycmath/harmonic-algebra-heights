import UhFinal

/-! Keep the coefficient of the last allowed power of the height
variable, as a polynomial in the grading variable. -/
noncomputable section
namespace Persist.Horizon.Reader
open Finset Reeve Partners Polynomial
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 190000

structure Lead (P : BiPoly) (d : ℕ) (v : Polynomial ℤ) : Prop where
  bound : P.natDegree ≤ d
  coeff : P.coeff d = v

variable {P Q : BiPoly} {d e : ℕ} {v w : Polynomial ℤ}

theorem Lead.mul (h : Lead P d v) (k : Lead Q e w) :
    Lead (P*Q) (d+e) (v*w) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add h.bound k.bound),?_⟩
  rw [coeff_mul_add_eq_of_natDegree_le h.bound k.bound,h.coeff,k.coeff]

theorem Lead.add_lower (h : Lead P d v) (k : Q.natDegree < d) :
    Lead (P+Q) d v := by
  refine ⟨natDegree_add_le_of_degree_le h.bound k.le,?_⟩
  rw [coeff_add,h.coeff,coeff_eq_zero_of_natDegree_lt k,add_zero]

theorem lead_one : Lead 1 0 1 := ⟨by simp,by simp⟩

theorem lead_bn (e : ℕ) : Lead (bn 1 e) 1 (-X^e) := by
  constructor
  · rw [bn,pow_one]
    exact natDegree_sub_le _ _ |>.trans (by simp)
  rw [bn,coeff_sub,coeff_C_mul_X_pow,if_pos rfl]
  simp [Polynomial.coeff_one]

theorem lead_denominator {I : Type} (u : I → ℕ) (s : Finset I) :
    Lead (∏ i ∈ s, bn 1 (u i)) s.card
      ((-1)^s.card * X^(∑ i ∈ s, u i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using lead_one
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,sum_insert hi]
    have h := (lead_bn (u i)).mul ih
    rw [add_comm 1] at h
    rw [pow_succ (-1 : Polynomial ℤ),pow_add]
    convert h using 1
    ring

theorem numerator_bound {I : Type} [Fintype I] (A : Levels I) (d : ℕ)
    (h : ∀ i, A.cost i ≤ d) : A.finiteNumerator.natDegree ≤ d := by
  refine natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro n hn
  rw [Levels.finiteNumerator,finset_sum_coeff]
  refine sum_eq_zero fun i _ => ?_
  rw [coeff_C_mul_X_pow,if_neg (ne_of_gt ((h i).trans_lt hn))]

theorem lead_numerator {I : Type} [Fintype I] (A : Levels I) (d : ℕ) (z : I)
    (hz : A.cost z = d) (h : ∀ i, i ≠ z → A.cost i < d) :
    Lead A.finiteNumerator d (X^(A.ord z)) := by
  constructor
  · apply numerator_bound
    intro i
    by_cases hi : i=z
    · exact hi.symm ▸ hz.le
    exact (h i hi).le
  rw [Levels.finiteNumerator,finset_sum_coeff,sum_eq_single_of_mem z (mem_univ z)]
  · rw [coeff_C_mul_X_pow,if_pos hz.symm]
  intro i _ hi
  rw [coeff_C_mul_X_pow,if_neg (ne_of_gt (h i hi))]

end Persist.Horizon.Reader
