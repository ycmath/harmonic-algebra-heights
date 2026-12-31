import DiTheorem
import MhSheets
import VsTransfer

noncomputable section
namespace Persist.Twelve
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

/-- Two letters with integer weights for every nontrivial coordinate. -/
structure Shape where
  a : ℕ
  q : ℕ
  W : ℕ
  deriving DecidableEq, Repr

def denom (x : ℕ) : Prop := 0<x ∧ x ∣ 12
def block (c : Shape) := c.a*c.q - c.W
def OK (c : Shape) : Prop :=
  denom c.a ∧ 1≤c.q ∧ c.W ≤ c.a ∧ denom (block c) ∧ c.q ≤ block c
def bill (c : Shape) (n : ℕ) := c.a*n - c.W*(n/c.q)
def period (c : Shape) := c.q*(12 / block c)
def pure (a : ℕ) : Shape := ⟨a,1,0⟩
def amount {k l : ℕ} (p : Fin l → Fin k) (w : Fin l → ℕ) (i : Fin k) : ℕ :=
  ∑ j,if p j=i then w j else 0

/-- A budget of four for the auxiliary lanes. -/
structure Data where
  k : ℕ
  l : ℕ
  a : Fin k → ℕ
  q : Fin k → ℕ
  p : Fin l → Fin k
  w : Fin l → ℕ
  total : ∑ i,a i = 4
  aux : ∀ j, denom (w j)
  ok : ∀ i, OK ⟨a i,q i,amount p w i⟩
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
  simpa [OK,pure,block,h] using h.1
lemma coin_ok (t : Data) (s : Bool) (i : Reg t) : OK (coin t s i) := by
  rcases i with _|(_|(_|i|j))
  · exact pure_ok 1 (by unfold denom;decide)
  · exact pure_ok 1 (by unfold denom;decide)
  · exact pure_ok (w s) (by cases s <;> simp [denom,w])
  · exact t.ok i
  · exact pure_ok _ (t.aux j)

@[simp] lemma pure_cost (a n : ℕ) : bill (pure a) n = a*n := by simp [pure,bill]

end Persist.Twelve
