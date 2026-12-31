import YfExact

/-! At a fixed grade the remaining exponents determine the first one.
    Both the initial height and every later nonempty grade therefore
    reduce to a predicate on the regular coordinates. -/
noncomputable section
namespace Persist.Twelve.Factors
open GeoJoin Finset
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

variable (t : Data)

lemma fixed_grade (s : Bool) (n j : ℕ) (R : RLabel t → Prop)
    (h₁ : ∀ v : Fresh t s n j, R (rest t v.val))
    (h₂ : ∀ u, R u → size u ≤ j ∧
      charge t s (combine t (j-size u) u) ≤ 12*n ∧ ¬broken t s n (combine t (j-size u) u)) :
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

theorem first (s : Bool) (j : ℕ) :
    Nat.card (Fresh t s 1 j)=Nat.card (Read.topSet (coin t s) s j) := by
  refine fixed_grade t s 1 j (fun u => size u≤j ∧ take s (j-size u)+pay (coin t s) u ≤ 12) ?_ ?_
  · intro v
    have h := v.property.1
    have e := v.property.2.1
    rw [length] at e
    rw [show j-size (rest t v.val)=v.val none by omega]
    exact ⟨by omega,h⟩
  intro u h
  refine ⟨h.1,h.2,?_⟩
  rintro ⟨a,b,ha,hb,he,_⟩
  omega

theorem T_tail (n j d : ℕ) (hn : 2≤n) (he : j+1+d=12*n) :
    Nat.card (Fresh t true n j)=Nat.card (Read.tailSet (coin t true) d) := by
  refine fixed_grade t true n j
    (fun u => ¬hit (coin t true) u ∧ pay (coin t true) u = d+size u) ?_ ?_
  · rintro ⟨v,hc,hj,hb⟩
    obtain ⟨hp,_,h⟩ := must_fill t hn v hc hb
    rw [length] at hj
    exact ⟨hp,by dsimp only;omega⟩
  rintro u ⟨hp,hc⟩
  have hm := Pack.bound _ (coin_ok t true) u hp
  have hs : (combine t (j-size u) u) none + 1 +
      pay (coin t true) (rest t (combine t (j-size u) u)) = 12*n := by
    rw [combine_none,rest_combine]
    omega
  exact ⟨by omega, possible t _ _ hs,unbroken t _ hp (by rw [combine_none];omega) hs⟩

end Persist.Twelve.Factors
