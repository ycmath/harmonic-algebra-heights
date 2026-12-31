import UcFinal
import UeTop

/-! Closed degree obstruction of a weighted basic block. The statement
uses the actual geometric realization. Only its all-height rank identity
is supplied by the caller. -/
noncomputable section
namespace Persist.Horizon.Corner
open GeoJoin Finset Reeve Polynomial Partners Growth
open scoped Classical
variable [sc : Scale]
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

open CentralJoin.Seed.Periods (plain_coeff)

/-- In the straight orientation the first period starts at exponent zero. -/
def straight_box (t : Data) : Levels (Block t false) :=
  (strip t false).restrict (trimK t false) (trim_inj t false)

lemma straight_remove (t : Data) :
    (bn 1 (horizontal t false) : GradedSeries) * (strip t false).gen =
      (straight_box t).gen := by
  let f (x : Strip t false) : Strip t false := (x.1+horizontal t false,x.2)
  refine Levels.strip _ f (trimK t false) ?_ (trim_inj t false) ?_ ?_ _ _ ?_ ?_
  · intro x y he
    exact Prod.ext (Nat.add_right_cancel (Prod.mk.inj he).1) (Prod.mk.inj he).2
  · intro x y he
    have h : x.1+horizontal t false=y.1.val := (Prod.mk.inj he).1
    have := y.1.isLt
    omega
  · intro x
    by_cases h : x.1 < horizontal t false
    · exact Or.inr ⟨(⟨x.1,h⟩,x.2),rfl⟩
    exact Or.inl ⟨(x.1-(horizontal t false),x.2),
      Prod.ext (Nat.sub_add_cancel (le_of_not_gt h)) rfl⟩
  · rintro ⟨k,p⟩
    let m := pay (coin t false) (fun i => (p i).val)
    change level (2*(k+L/2) + m) = 1 + level (2*k+m)
    rw [Nat.mul_add,Nat.mul_div_cancel' two_dvd,add_right_comm,level_step]
  rintro ⟨k,p⟩
  change k+horizontal t false+(∑ i, (p i).val) =
    horizontal t false+(k+(∑ i, (p i).val))
  omega

/-- Identify the original split numerator with the ordinary residue box. -/
lemma straight_top (t : Data) :
    top t false = (straight_box t).finiteNumerator := by
  apply Polynomial.coe_inj.mp
  rw [← Levels.finite_clear,← straight_remove,separate,mul_add,remove_k,mul_add,
    mul_left_comm _ (bn 1 (horizontal t false) : GradedSeries),
    Levels.finite_clear,Levels.finite_clear,top,Polynomial.coe_add,Polynomial.coe_mul]

/-- The corner contributes exactly one monomial in the largest grading degree. -/
theorem short_exact (t : Data) :
    qdeg (top t false) = horizontal t false + total t false - 1 := by
  have ht : (straight_box t).ord (tipPoint t false) =
      horizontal t false + total t false - 1 := by
    change horizontal t false - 1 + total t false = _
    have := hor_pos t false
    omega
  have hi (u : Block t false) (h : (straight_box t).ord (tipPoint t false) ≤
      (straight_box t).ord u) : u = tipPoint t false := by
    apply block_only t false
    rw [block_q,block_q]
    change (tipPoint t false).1.val + wtGrade t false (tipPoint t false).2 ≤
      u.1.val + wtGrade t false u.2 at h
    omega
  rw [straight_top,←ht,qdeg]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · refine natDegree_le_iff_coeff_eq_zero.mpr ?_
    intro n hn
    rw [plain_coeff _ _ n hi hn.le,if_neg (ne_of_gt hn)]
  rw [plain_coeff _ _ _ hi le_rfl,if_pos rfl]
  exact pow_ne_zero _ X_ne_zero



theorem price (t : Data) (s : Bool) (hc : Counts t s) :
    CentralJoin.Price (body t s) (if s then 1 else 0) := by
  haveI := (Geometry.simple t s).ne
  let a : RationalAt false (body t s) := (clearing t s hc).rat
  refine ⟨a,?_⟩
  have he := amount_of a (model _ _) (clearing t s hc)
  rw [Geometry.dimension,den_degree,sum_radix,reg_count] at he
  cases s
  · rw [short_exact] at he
    have := hor_pos t false
    rw [if_neg (by decide : ¬false=true)]
    omega
  rw [long] at he
  rw [if_pos rfl]
  omega

end Persist.Horizon.Corner
