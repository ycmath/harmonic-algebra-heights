import UgGrid

noncomputable section
namespace Persist.Horizon
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
variable [sc : Scale]
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000
namespace Nodes
open Stack MvPolynomial Geometry UnitGap.Stairs
variable {t : Data} {s : Bool} {n m j : ℕ}
lemma local_power (β : Slots t → ℤ) (s : Bool) (n : ℕ) (a : Ax t) (m : ℕ) :
    Moments.Harm (fun p => realAt (spot t β s n a m p)) m (X a ^ m) := by
  rcases a with _|a
  · cases s
    · apply Sheets.Tiles.straight _ _ _ (pack (t:=t) (0:ℤ) 0 0 0 0 β - n • centre t false)
      intro i hi
      refine ⟨⟨(i,0),by simpa using hi⟩,?_⟩
      rintro (_|(_|(_|(_|i|j)))) <;> simp [spot,bare,pack]
      ring
    exact local_tilt t β _ _
  apply Sheets.Tiles.straight _ _ _ 0
  intro i hi
  refine ⟨⟨(i,0),by simpa using hi⟩,?_⟩
  intro j
  simp [spot]

abbrev Picks (t : Data) (v : Label t) := (a : Ax t) → Tile (v a)
def bundle (β : Slots t → ℤ) (s : Bool) (n : ℕ) (v : Label t) (S : Finset (Ax t)) (p : Picks t v) : Ax t → ℤ :=
  ∑ a∈S,spot t β s n a (v a) (p a)
omit sc in
lemma cast_sum {σ : Type} (x y : σ → ℤ) : realAt (x+y)=realAt x + realAt y := by
  funext j; simp [realAt]

lemma bundle_power (β : Slots t → ℤ) (s : Bool) (n : ℕ) (v : Label t) (S : Finset (Ax t)) :
    Moments.Harm (fun p => realAt (bundle β s n v S p)) (∑ a ∈ S,v a) (∏ a ∈ S,X a^v a) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty,prod_empty]
    exact Moments.harm_one (fun a => Classical.choice (inhabited _))
  | @insert a S ha ih =>
    rw [sum_insert ha,prod_insert ha]
    refine Moments.product (local_power β s n a (v a)) ih ?_
    intro z p
    refine ⟨Function.update p a z,?_⟩
    dsimp only [bundle]
    rw [sum_insert ha,Function.update_self,cast_sum]
    congr 2
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (show j≠a from fun e => ha (e ▸ hj))]

lemma all_power (β : Slots t → ℤ) (s : Bool) (n : ℕ) (v : Label t) :
    Moments.Harm (fun p => realAt (bundle β s n v univ p)) (size v) (base t v) := by
  rw [base,monomial_eq,map_one,one_mul,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  exact bundle_power β s n v univ

end Nodes

end Persist.Horizon
