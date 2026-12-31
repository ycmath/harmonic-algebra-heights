import UfExact

/-! At a fixed grade the remaining exponents determine the first one.
    Both the initial height and every later nonempty grade therefore
    reduce to a predicate on the regular coordinates. -/
noncomputable section
namespace Persist.Horizon.Factors
open GeoJoin Finset
open scoped Classical
variable [sc : Scale]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

variable (t : Data)

lemma fixed_grade (s : Bool) (n j : ℕ) (R : RLabel t → Prop)
    (h₁ : ∀ v : Fresh t s n j, R (rest t v.val))
    (h₂ : ∀ u, R u → size u ≤ j ∧
      charge t s (combine t (j-size u) u) ≤ L*n ∧ ¬broken t s n (combine t (j-size u) u)) :
    Nat.card (Fresh t s n j)=Nat.card {u : RLabel t // R u} := by
  refine Nat.card_congr {
    toFun := fun v => ⟨rest t v.val,h₁ v⟩
    invFun := fun u => ⟨combine t (j-size u.val) u.val,(h₂ _ u.property).2.1,
      by rw [length,combine_none,rest_combine,Nat.sub_add_cancel (h₂ _ u.property).1],
      (h₂ _ u.property).2.2⟩
    left_inv := ?_
    right_inv := fun _ => rfl }
  intro v
  refine Subtype.ext ?_
  change combine t (j-size (rest t v.val)) (rest t v.val) = v.val
  have hj := v.property.2.1
  rw [length] at hj
  rw [show j-size (rest t v.val)=v.val none by omega,recombine]

/-- The height determines the first exponent. This formulation retains
all grades, including those above L*n from coordinates with q=B+1. -/
theorem T_tail (n j : ℕ) (hn : 2≤n) :
    Nat.card (Fresh t true n j)=Nat.card {u : Reg t → ℕ //
      pay (coin t true) u < L ∧ j+1+pay (coin t true) u = L*n+size u} := by
  refine fixed_grade t true n j
    (fun u => pay (coin t true) u < L ∧
      j+1+pay (coin t true) u = L*n+size u) ?_ ?_
  · rintro ⟨v,hc,hj,hb⟩
    obtain ⟨hp,_,h⟩ := must_fill t hn v hc hb
    rw [length] at hj
    exact ⟨hp,by dsimp only;omega⟩
  rintro u ⟨hp,hc⟩
  have hm := Nat.mul_le_mul_left L hn
  rw [Nat.mul_two] at hm
  refine ⟨by omega,(exact_T t hn _).mpr ?_⟩
  rw [combine_none,rest_combine]
  exact ⟨hp,by omega⟩

end Persist.Horizon.Factors
