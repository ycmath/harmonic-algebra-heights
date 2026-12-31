import YrCloud
import YrMarks

/-! The last unit-weight coordinates only see the nearest forbidden
    total.  No invariant about the input mask or the capacity is needed. -/
noncomputable section
namespace Persist.Twelve.Read.Units
open Finset
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 210000

/-- Earlier reachable totals up through 12 still fall short after j units. -/
def Safe (b j : ℕ) : Prop :=
  ∀ i : ℕ, i≤12 → b.testBit i=true → i+j<12

/-- Look at the k low bits, from the largest to the smallest.
    If there is no recorded bit, the whole capacity remains available. -/
def search (m b : ℕ) : ℕ → ℕ
  | 0 => m
  | k+1 => if b.testBit k then min m (11-k) else search m b k

def room (m b : ℕ) := search m b 12

lemma search_ok (m b j k : ℕ) (hk : k≤12) :
    j ≤ search m b k ↔ j ≤ m ∧ ∀ i : ℕ,i<k → b.testBit i=true → i+j<12 := by
  induction k with
  | zero => simp [search]
  | succ k ih =>
    rw [search]
    split
    · next h =>
      constructor
      · intro h₀
        refine ⟨by omega,fun i hi _ => by omega⟩
      rintro ⟨hm,hl⟩
      have := hl k (by omega) h
      omega
    next h =>
      rw [ih (by omega)]
      constructor
      · rintro ⟨hm,he⟩
        refine ⟨hm,?_⟩
        intro i hi hbit
        have hne : i≠k := fun e => h (e ▸ hbit)
        exact he i (by omega) hbit
      exact fun ⟨hm,he⟩ => ⟨hm,fun i hi => he i (by omega)⟩

lemma room_ok (m b j : ℕ) (hb : b.testBit 12≠true) :
    j ≤ room m b ↔ j ≤ m ∧ Safe b j := by
  rw [room,search_ok _ _ _ _ (by decide)]
  constructor
  · rintro ⟨hm,he⟩
    refine ⟨hm,?_⟩
    intro i hi hbit
    have hne : i≠12 := fun e => hb (e ▸ hbit)
    exact he i (by omega) hbit
  exact fun ⟨hm,he⟩ => ⟨hm,fun i hi => he i hi.le⟩

lemma room_le (m b : ℕ) : room m b ≤ m :=
  ((search_ok m b (room m b) 12 (by decide)).mp le_rfl).1

lemma pure_reach (a b z : ℕ) :
    (advance (pure 1) a b).testBit z=true ↔
      ∃ k, k≤a ∧ k≤z ∧ b.testBit (z-k)=true := by
  rw [advance_iff]
  simp only [pure_cost,one_mul]
  constructor
  · exact fun ⟨k,h,_,e,u⟩ => ⟨k,h,e,u⟩
  exact fun ⟨k,h,e,u⟩ => ⟨k,h,Nat.add_sub_of_le h,e,u⟩

lemma safe_shift (a b j : ℕ) :
    Safe (advance (pure 1) a b) j ↔ Safe b (a+j) := by
  constructor
  · intro hx i hi hb
    let k := min a (12-i)
    have hv : (advance (pure 1) a b).testBit (i+k)=true :=
      (pure_reach ..).mpr ⟨k,min_le_left ..,Nat.le_add_left ..,by rw [Nat.add_sub_cancel];exact hb⟩
    have he := hx (i+k) (by unfold k;omega) hv
    unfold k at he
    omega
  intro h i hi hb
  obtain ⟨k,ha,hk,he⟩ := (pure_reach ..).mp hb
  have hv := h (i-k) (by omega) he
  omega

lemma safe_zero (b : ℕ) : Safe b 0 ↔ b.testBit 12≠true := by
  constructor
  · intro h he
    exact (by have := h 12 le_rfl he;omega)
  intro hb i hi hbit
  have hne : i≠12 := fun e => hb (e ▸ hbit)
  omega

lemma keep (m b a : ℕ) (hb : b.testBit 12≠true) (ha : a ≤ m) :
    (advance (pure 1) a b).testBit 12≠true ↔ a ≤ room m b := by
  rw [←safe_zero,safe_shift,Nat.add_zero,room_ok m b _ hb,and_iff_right ha]

lemma remaining (m b a : ℕ) (hb : b.testBit 12≠true) (ha : a ≤ room m b) :
    room (m-a) (advance (pure 1) a b)=room m b-a := by
  have hl := room_le m b
  have hbit := (keep m b a hb (ha.trans hl)).mpr ha
  have he (j : ℕ) : j ≤ room (m-a) (advance (pure 1) a b) ↔ j ≤ room m b-a := by
    rw [room_ok _ _ _ hbit,safe_shift,show j ≤ room m b-a ↔ a+j ≤ room m b by omega,
      room_ok _ _ _ hb]
    have ht : j ≤ m-a ↔ a+j ≤ m := by omega
    rw [ht]
  exact le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl)

end Persist.Twelve.Read.Units
