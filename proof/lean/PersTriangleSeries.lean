import PersRanks

/-! Weighted finite levels and their ordinary generating series. Removing
a translation of the index set multiplies the series by a binomial. -/
noncomputable section
namespace Persist.Partners
open Reeve GeoJoin Polynomial Finset
open scoped Classical
set_option maxHeartbeats 1000000

structure Levels (I : Type) where
  cost : I → ℕ
  ord : I → ℕ
  finite : ∀ n : ℕ, {i | cost i ≤ n}.Finite

namespace Levels
variable {I J : Type}

def bag (A : Levels I) (n : ℕ) := (A.finite n).toFinset

@[simp] theorem mem_bag (A : Levels I) (n : ℕ) (i : I) :
    i ∈ A.bag n ↔ A.cost i ≤ n := Set.Finite.mem_toFinset _

def row (A : Levels I) (n : ℕ) : ℤ[X] := ∑ i ∈ A.bag n, X ^ A.ord i

def gen (A : Levels I) : GradedSeries := PowerSeries.mk A.row

def restrict (A : Levels I) (g : J → I) (hg : Function.Injective g) : Levels J where
  cost j := A.cost (g j)
  ord j := A.ord (g j)
  finite n := (A.finite n).preimage hg.injOn

theorem bn_coeff (A : Levels I) (c d n : ℕ) :
    PowerSeries.coeff n ((bn c d : GradedSeries) * A.gen) =
      A.row n - X ^ d * (if c ≤ n then A.row (n-c) else 0) := by
  rw [bn, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_pow, Polynomial.coe_X, sub_mul, one_mul, mul_assoc, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', gen, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk]

/-- If g enumerates the complement of the range of a cost/order shift f,
multiplying by the shift binomial keeps precisely those g-indices. -/
theorem strip (A : Levels I) (f : I → I) (g : J → I) (hf : Function.Injective f)
    (hg : Function.Injective g) (hsep : ∀ i j, f i ≠ g j)
    (hcover : ∀ i, (∃ k, f k = i) ∨ (∃ j, g j = i)) (c d : ℕ)
    (hc : ∀ i, A.cost (f i) = c + A.cost i) (hd : ∀ i, A.ord (f i) = d + A.ord i) :
    (bn c d : GradedSeries) * A.gen = (A.restrict g hg).gen := by
  let T := A.restrict g hg
  ext1 n
  rw [bn_coeff, gen, PowerSeries.coeff_mk]
  let U := (T.bag n).image g
  let W := if c ≤ n then (A.bag (n-c)).image f else ∅
  have hW (i : I) : i ∈ W ↔ ∃ k, c + A.cost k ≤ n ∧ f k = i := by
    unfold W
    split
    · rw [mem_image]
      exact exists_congr fun k => and_congr_left fun _ => by rw [mem_bag]; omega
    · simp only [notMem_empty, false_iff, not_exists, not_and]
      omega
  have hU (i : I) : i ∈ U ↔ ∃ j, A.cost (g j) ≤ n ∧ g j = i := by
    simp [U, T, restrict]
  have hdis : Disjoint U W := by
    apply disjoint_left.mpr
    intro i hi hi'
    obtain ⟨j, _, hj⟩ := (hU i).mp hi
    obtain ⟨k, _, hk⟩ := (hW i).mp hi'
    exact hsep k j (hk.trans hj.symm)
  have he : A.bag n = U ∪ W := by
    ext i
    rw [mem_bag, mem_union, hU, hW]
    constructor
    · intro hi
      rcases hcover i with ⟨k,rfl⟩|⟨j,rfl⟩
      · exact .inr ⟨k, by rwa [← hc], rfl⟩
      · exact .inl ⟨j, hi, rfl⟩
    · rintro (⟨j,hj,rfl⟩|⟨k,hk,rfl⟩)
      · exact hj
      · rwa [hc]
  have hsum : ∑ i ∈ W, (X : ℤ[X]) ^ A.ord i =
      X ^ d * (if c ≤ n then A.row (n-c) else 0) := by
    unfold W
    split
    · rw [sum_image hf.injOn, row, mul_sum]
      exact sum_congr rfl fun i _ => by rw [hd, pow_add]
    · simp
  rw [row, he, sum_union hdis, hsum, add_sub_cancel_right]
  exact sum_image hg.injOn

def finiteNumerator [Fintype I] (A : Levels I) : BiPoly :=
  ∑ i, C (X ^ A.ord i) * X ^ A.cost i

lemma row_finite [Fintype I] (A : Levels I) (n : ℕ) :
    A.row n = ∑ i, if A.cost i ≤ n then X ^ A.ord i else 0 := by
  rw [row, bag, Set.Finite.toFinset_setOf, sum_filter]

theorem finite_clear [Fintype I] (A : Levels I) :
    (bn 1 0 : GradedSeries) * A.gen = (A.finiteNumerator : GradedSeries) := by
  ext1 n
  rw [bn_coeff, pow_zero, one_mul, Polynomial.coeff_coe, finiteNumerator,
    finset_sum_coeff, row_finite]
  by_cases h : 1 ≤ n
  · rw [if_pos h, row_finite, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [coeff_C_mul_X_pow]
    split_ifs <;> first | omega | simp
  · rw [if_neg h, sub_zero]
    refine sum_congr rfl fun i _ => ?_
    rw [coeff_C_mul_X_pow]
    split_ifs <;> first | omega | rfl

end Levels
end Persist.Partners
