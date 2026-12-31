import XcRows
import YnSchedule

noncomputable section
namespace Persist.Horizon
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

/-- The regular denominations form a divisibility chain.
The physical packing also permits 2 and 3 below six. -/
class Scale where
  level : ℕ
  big : 12 ≤ level
  six : 6 ∣ level
  regular : ℕ → Prop
  unit : regular 1
  sixth : regular 6
  admissible : ∀ i, regular i → 0 < i ∧ i ∣ level ∧ (i=1 ∨ i=2 ∨ i=3 ∨ 6 ∣ i)
  ordered : ∀ i j, regular i → regular j → i ∣ j ∨ j ∣ i

variable [cap : Scale]
abbrev L : ℕ := cap.level
abbrev chain (i : ℕ) : Prop := cap.regular i

theorem L_big : 12 ≤ L := cap.big
theorem L_pos : 0 < L := lt_of_lt_of_le (by decide : 0<12) L_big
theorem six_dvd : 6 ∣ L := cap.six
theorem two_dvd : 2 ∣ L := dvd_trans (by decide : 2∣6) six_dvd
theorem three_dvd : 3 ∣ L := dvd_trans (by decide : 3∣6) six_dvd

/-- Two letters with integer weights for every nontrivial coordinate. -/
structure Shape where
  a : ℕ
  q : ℕ
  W : ℕ
  deriving DecidableEq, Repr

def denom (x : ℕ) : Prop := 0<x ∧ x ∣ L ∧ (chain x ∨ x=2 ∨ x=3)
def block (c : Shape) := c.a*c.q - c.W
def OK (c : Shape) : Prop :=
  denom c.a ∧ 1≤c.q ∧ c.W ≤ c.a ∧ denom (block c) ∧ c.q ≤ block c + 1
def bill (c : Shape) (n : ℕ) := c.a*n - c.W*(n/c.q)
def period (c : Shape) := c.q*(L / block c)
def pure (a : ℕ) : Shape := ⟨a,1,0⟩
def amount {k l : ℕ} (p : Fin l → Fin k) (w : Fin l → ℕ) (i : Fin k) : ℕ :=
  ∑ j,if p j=i then w j else 0

lemma of_chain {i : ℕ} (hi : chain i) : denom i :=
  ⟨(cap.admissible i hi).1,(cap.admissible i hi).2.1,Or.inl hi⟩
theorem one_chain : chain 1 := cap.unit
theorem six_chain : chain 6 := cap.sixth
theorem one_denom : denom 1 := of_chain one_chain
theorem two_denom : denom 2 := ⟨by decide,two_dvd,Or.inr (Or.inl rfl)⟩
theorem three_denom : denom 3 := ⟨by decide,three_dvd,Or.inr (Or.inr rfl)⟩
theorem six_denom : denom 6 := of_chain six_chain

/-- The auxiliary lanes carry all but eight capacity units. -/
structure Data where
  k : ℕ
  l : ℕ
  a : Fin k → ℕ
  q : Fin k → ℕ
  p : Fin l → Fin k
  w : Fin l → ℕ
  total : ∑ i,a i = L-8
  aux : ∀ j, denom (w j)
  ok : ∀ i, OK ⟨a i,q i,amount p w i⟩
  straight : ∀ i, chain (a i)
  long : ∀ i, chain (block ⟨a i,q i,amount p w i⟩)
  small : ∀ j, chain (w j)
  depth : ∀ j, 2 ≤ q (p j)

abbrev Lane (t : Data) := Fin t.k
abbrev Slots (t : Data) := Fin t.l
abbrev Rest (t : Data) := Option (Lane t ⊕ Slots t)
abbrev Reg (t : Data) := Option (Option (Rest t))
abbrev Ax (t : Data) := Option (Reg t)
abbrev Label (t : Data) := Ax t → ℕ
abbrev Vert (t : Data) := Option (Ax t)

def W (t : Data) := amount t.p t.w
def lane (t : Data) (i : Lane t) : Shape := ⟨t.a i,t.q i,W t i⟩
def w (s : Bool) : ℕ := if s then 6 else 3
def coin (t : Data) (s : Bool) : Reg t → Shape
  | none => pure 1
  | some none => pure 1
  | some (some none) => pure (w s)
  | some (some (some (.inl i))) => lane t i
  | some (some (some (.inr j))) => pure (t.w j)

def pay {σ : Type} [Fintype σ] (cs : σ → Shape) (v : σ → ℕ) := ∑ i,bill (cs i) (v i)
def size {σ : Type} [Fintype σ] (v : σ → ℕ) := ∑ i,v i
def take (s : Bool) (i : ℕ) := if s then UnitGap.wob i else 2*i
def charge (t : Data) (s : Bool) (v : Label t) :=
  take s (v none)+pay (coin t s) (v ∘ some)

lemma pure_ok (a : ℕ) (h : denom a) : OK (pure a) := by
  simp [OK,pure,block,h]
lemma coin_ok (t : Data) (s : Bool) (i : Reg t) : OK (coin t s i) := by
  rcases i with _|(_|(_|i|j))
  · exact pure_ok 1 one_denom
  · exact pure_ok 1 one_denom
  · exact pure_ok (w s) (by cases s; exact three_denom; exact six_denom)
  · exact t.ok i
  · exact pure_ok _ (t.aux j)

omit cap in
@[simp] lemma pure_cost (a n : ℕ) : bill (pure a) n = a*n := by simp [pure,bill]

lemma chain_coin (t : Data) (i : Reg t) :
    chain (coin t true i).a ∧ chain (block (coin t true i)) := by
  rcases i with _|(_|(_|i|j))
  · exact ⟨one_chain,one_chain⟩
  · exact ⟨one_chain,one_chain⟩
  · exact ⟨six_chain,six_chain⟩
  · exact ⟨t.straight i,t.long i⟩
  · exact ⟨t.small j,by simpa [coin,pure,block] using t.small j⟩

end Persist.Horizon
