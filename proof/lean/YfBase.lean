import YaForms
import YaRead
import YbFinal

/-! Split the first exponent from the remaining weighted variables.
    The regular input has a cost-preserving decomposition at every height. -/
noncomputable section
namespace Persist.Twelve.Factors
open GeoJoin Finset
open scoped Classical
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 200000

abbrev RLabel (t : Data) := Reg t → ℕ
def combine (t : Data) (i : ℕ) (v : RLabel t) : Label t := fun a => a.elim i v
def rest (t : Data) (v : Label t) : RLabel t := v ∘ some

variable (t : Data)

@[simp] lemma combine_none (i : ℕ) (v : RLabel t) : combine t i v none=i := rfl
@[simp] lemma recombine (v : Label t) : combine t (v none) (rest t v)=v := by
  funext a
  cases a <;> rfl
@[simp] lemma rest_combine (i : ℕ) (v : RLabel t) : rest t (combine t i v)=v := rfl
lemma combine_add (a b : ℕ) (u v : RLabel t) :
    combine t a u + combine t b v = combine t (a+b) (u+v) := by
  funext i
  cases i <;> rfl

lemma amount (s : Bool) (v : Label t) :
    charge t s v=take s (v none)+pay (coin t s) (rest t v) := rfl
lemma length (v : Label t) : size v=v none+size (rest t v) :=
  Fintype.sum_option _

lemma regular (s : Bool) (v : RLabel t) : size v ≤ pay (coin t s) v :=
  pay_ge _ (coin_ok t s) v

def regularCoin : Ax t → Shape
  | none => pure 2
  | some i => coin t false i

lemma regular_ok (i : Ax t) : OK (regularCoin t i) := by
  cases i with
  | none => exact pure_ok 2 (by unfold denom;decide)
  | some i => exact coin_ok t false i

lemma paid_R (v : Label t) : charge t false v=pay (regularCoin t) v := by
  conv_rhs => rw [pay,Fintype.sum_option]
  rw [regularCoin,pure_cost]
  rfl

lemma broken_R (n : ℕ) (hn : 2≤n) (v : Label t) (hc : charge t false v ≤ 12*n) :
    broken t false n v := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  rw [paid_R] at hc
  obtain ⟨u,w,he,hu,hw,_⟩ := Pack.cut _ (regular_ok t) v m (by omega) hc
  exact ⟨1,m,by decide,by omega,by omega,u,w,by rw [paid_R];exact hu,by rw [paid_R];exact hw,he⟩

theorem none_R (n j : ℕ) (hn : 2≤n) : Nat.card (Fresh t false n j)=0 := by
  apply Nat.card_eq_zero.mpr
  left
  exact ⟨fun x => x.property.2.2 (broken_R t n hn x.val x.property.1)⟩

end Persist.Twelve.Factors
