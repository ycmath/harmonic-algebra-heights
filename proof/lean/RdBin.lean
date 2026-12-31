import PersFactors
import RaFlip

/-! Transposition gives the degree of a binomial, including a pure
dilation factor. Nonvanishing is separate because bn 0 0 = 0. -/
noncomputable section
namespace Persist.Growth
open Reeve Polynomial

theorem qdeg_pow (P : BiPoly) (n : ℕ) : qdeg (P^n) = n*qdeg P := by
  rw [qdeg,map_pow,natDegree_pow,qdeg]

theorem qdeg_bn (a b : ℕ) : qdeg (bn a b) = b := by
  have hf : flip (bn a b) = 1 - C (X^a) * X^b := by
    simp only [bn,map_sub,map_one,map_mul,map_pow,flip_CX,flip_X,mul_comm]
  rw [qdeg,hf]
  by_cases hb : b=0
  · rw [hb,pow_zero,mul_one,←map_one C,←map_sub,natDegree_C]
  have ht : (C (X^a) * X^b : BiPoly).natDegree = b :=
    natDegree_C_mul_X_pow _ _ (pow_ne_zero _ X_ne_zero)
  rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [natDegree_one,ht]; omega),ht]

theorem bn_nonzero (a b : ℕ) (h : 0 < a+b) : bn a b ≠ 0 := by
  by_cases hb : b=0
  · exact bn_ne _ _ (by omega)
  intro he
  have := qdeg_bn a b
  rw [he,qdeg,map_zero,natDegree_zero] at this
  exact hb this.symm

end Persist.Growth
