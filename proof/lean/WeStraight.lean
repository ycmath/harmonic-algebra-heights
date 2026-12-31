import UhFinal

/-! For the straight block the first coordinate has period L/2 even
at exponent zero. Keeping the residues 0 through L/2-1 removes the
artificial cancellation at height d in the general split formula. -/
noncomputable section
namespace Persist.Horizon.Corner
open GeoJoin Reeve Polynomial Finset Partners Growth
open scoped Classical
variable [sc : Scale]
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 190000

def full (t : Data) (s : Bool) : Levels (Block t s) :=
  (strip t s).restrict (trimK t s) (trim_inj t s)

lemma remove_straight (t : Data) :
    (bn 1 (horizontal t false) : GradedSeries) * (strip t false).gen =
      (full t false).gen := by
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

theorem clearing_straight (t : Data) :
    Clearing (series false (body t false)) (full t false).finiteNumerator (den t false) := by
  refine ⟨den_ne t false,?_⟩
  rw [series_eq t false (counted t false),den,Polynomial.coe_mul,Polynomial.coe_mul,
    mul_assoc,mul_assoc,remove,remove_straight,Levels.finite_clear]

end Persist.Horizon.Corner
