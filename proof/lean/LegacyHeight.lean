import LegacyCost
import LegacyStraight

/- Specialization of P10 v0.9 WeHeight, without a chain hypothesis. -/
/-! The tilted box starts at horizontal exponent one and the regular
box starts at zero. Both have a unique last-height label, with total
cost exactly one above the preceding height. -/
noncomputable section
namespace Persist.Twelve.Corner
open GeoJoin Finset Reeve Polynomial Partners Growth
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 210000

private def level (i : ℕ) := (i+11)/12
private lemma level_next (n : ℕ) : level (12*n+1) = n+1 := by unfold level;omega
private lemma level_le (i n : ℕ) : level i ≤ n ↔ i ≤ 12*n := by unfold level;omega

def box (t : Data) (s : Bool) : Levels (Block t s) :=
  if s then block t s else full t s

def firstCost (s : Bool) (n : ℕ) : ℕ := if s then n+2 else 2*n

def energy (t : Data) (s : Bool) (x : Block t s) :=
  firstCost s x.1.val + weight t s x.2

lemma box_cost (t : Data) (s : Bool) (x : Block t s) :
    (box t s).cost x = level (energy t s x) := by
  cases s
  · rfl
  change level (Twelve.take true (x.1.val+1)+weight t true x.2) = _
  simp [energy,firstCost,Twelve.take,UnitGap.wob]

lemma box_tip_order (t : Data) (s : Bool) :
    (box t s).ord (tipPoint t s) =
      horizontal t s - 1 + total t s + (if s then 1 else 0) := by
  cases s
  · rfl
  rw [box,if_pos rfl,tip_size,if_pos rfl]
  have := hor_pos t true
  omega

lemma firstCost_strict (s : Bool) : StrictMono (firstCost s) := by
  intro i j h
  cases s <;> simp only [firstCost,if_true,Bool.false_eq_true,if_false] <;> omega

lemma energy_tip (t : Data) (s : Bool) :
    energy t s (tipPoint t s) = 12 * Fintype.card (Reg t) + 1 := by
  rw [energy,tipPoint,weight_end]
  cases s
  · have he : 2*(12/2:ℕ)=12 := by decide
    have := bill_straight t
    change 2*(12/2-1)+bill t false=_
    omega
  have := bill_tilt t
  change 12-1+2+bill t true=_
  omega

lemma energy_eq (t : Data) (s : Bool) (x : Block t s)
    (h : energy t s (tipPoint t s) ≤ energy t s x) : x=tipPoint t s := by
  have hx : x.1.val ≤ horizontal t s-1 := by have := x.1.isLt;omega
  have hw := weight_le t s x.2
  change firstCost s (horizontal t s-1)+bill t s ≤ firstCost s x.1.val + weight t s x.2 at h
  have he : firstCost s x.1.val = firstCost s (horizontal t s-1) :=
    ((firstCost_strict s).monotone hx).antisymm (by omega)
  refine Prod.ext (Fin.ext ((firstCost_strict s).injective he)) ?_
  exact weight_eq t s x.2 (by omega)

theorem cost_at_tip (t : Data) (s : Bool) :
    (box t s).cost (tipPoint t s) = Fintype.card (Reg t) + 1 := by
  rw [box_cost,energy_tip,level_next]

theorem below_tip (t : Data) (s : Bool) (x : Block t s) (hne : x ≠ tipPoint t s) :
    (box t s).cost x ≤ Fintype.card (Reg t) := by
  have hlt := lt_of_not_ge (mt (energy_eq t s x) hne)
  rw [energy_tip] at hlt
  rw [box_cost,level_le]
  exact Nat.le_of_lt_succ hlt

theorem face_height (t : Data) (x : Edge t true) :
    (face t true).cost x ≤ Fintype.card (Reg t) - 1 := by
  change level (Twelve.take true 0 + weight t true x) ≤ _
  rw [show Twelve.take true 0=0 by rfl,zero_add,level_le,Nat.mul_sub,Nat.mul_one]
  have := bill_tilt t
  have := weight_le t true x
  omega

end Persist.Twelve.Corner
