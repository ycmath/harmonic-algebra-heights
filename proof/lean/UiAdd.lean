import UiSection

noncomputable section
namespace Persist.Growth.Parity
open GeoJoin Reeve Polynomial Finset
open scoped Classical
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000

variable {P Q : Body} {N D : BiPoly} {s : Bool}

lemma ht_bn (b : ℕ) : ht (bn 1 b) = 1 := by
  have h : Growth.flip (bn 1 b) = 1 - C X * X^b := by
    simp only [bn,map_sub,map_one,map_mul,map_pow,flip_CX,flip_X,pow_one,mul_comm]
  change ((Growth.flip _).coeff (qdeg _)).natDegree=_
  rw [qdeg_bn,h,coeff_sub,coeff_one,coeff_C_mul_X_pow,if_pos rfl]
  by_cases e : b=0
  · rw [if_pos e,natDegree_sub_eq_right_of_natDegree_lt (by simp),natDegree_X]
  rw [if_neg e,zero_sub,natDegree_neg,natDegree_X]

structure Mark (P : Body) (d y : ℕ) : Prop where
  simplex : Simple P
  decomposition : idp P
  origin : inside P 1 0
  dimension : dim P=d
  degrees : ∃ (a : RationalAt false P) (b : RationalAt true P),
    amount false P a = 0 ∧ amount true P b = y ∧ infinity b=0

variable {a b i j : ℕ}

end Persist.Growth.Parity
