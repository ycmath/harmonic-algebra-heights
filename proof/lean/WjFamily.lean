import WgFamily
import WiHorizon

/-! The very same inductive family as the finite reader. Membership
is attached to each witness, including the common reference. -/
noncomputable section
namespace Persist.Horizon.Reader
open GeoJoin Harmonic Finset Growth CentralJoin
open Book
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000

def membership : Book.Paired.Property := fun P _ _ => Family P

instance closed_membership : Book.Paired.Closed membership where
  point := Family.point
  segment := Family.segment
  seed := fun t s => Family.seed t s
  insert := fun v _ _ p q => Family.insert v p q

def Simultaneous (n m d : ℕ) (s : Demands) : Prop :=
  ∃ (Q : Body) (b : ℕ), Family Q ∧ Realizes Q d b ∧ 0 < b ∧
    ∀ u ∈ s, ∃ (P : Body) (a : ℕ), Family P ∧ Realizes P d a ∧ 0 < a ∧
      (a:ℤ)-b=u.1 ∧ Joint.Shared P Q ∧ RelativeRows n m P Q u.2

theorem Simultaneous.forget {n m d : ℕ} {s : Demands} (g : Simultaneous n m d s) :
    Book.Simultaneous n m d s :=
  Book.Paired.SimultaneousIn.forget (C:=membership) g

theorem program (n : ℕ) (hn : 1 ≤ n) (s : Demands) (hc : ∀ u∈s, Conforming n u.2)
    (m : ℕ) (hm : threshold n s ≤ m) : ∃ d₀, ∀ d≥d₀, Simultaneous n m d s :=
  Book.Paired.program membership n hn s hc m hm

theorem finite_quotient (n : ℕ) (hn : 1 ≤ n) (s : Demands) :
    (∀ u∈s, Conforming n u.2) ↔
      ∃ m₀, ∀ m≥m₀, ∃ d₀, ∀ d≥d₀, Simultaneous n m d s :=
  Book.Paired.finite_quotient membership n hn s

def Conclusion (h j : ℕ) : Prop :=
  ∃ (P Q : Body) (d a : ℕ), Family P ∧ Family Q ∧ Realizes P d (a+1) ∧
    Realizes Q d a ∧ Joint.Shared P Q ∧ Hidden.EqualTo P Q h ∧
    (∀ i r, 0 < i → i ≤ h → Module.finrank ℝ (old P i r)=Module.finrank ℝ (old Q i r)) ∧
    row P (h+1)-row Q (h+1) = move j ∧
    (∀ r, (Module.finrank ℝ (old P (h+1) r) : ℤ) - Module.finrank ℝ (old Q (h+1) r) =
      (if r=j+2 then (1:ℤ) else 0) - (if r=j+1 then (1:ℤ) else 0)) ∧ 0 < a

theorem adjacent (h j : ℕ) (hh : 1 ≤ h) (hj : Range.band h h j) : Conclusion h j :=
  Book.Paired.adjacent membership h j hh hj

theorem horizon (h : ℕ) (hh : 1 ≤ h) : Conclusion h (Range.cap h) :=
  Book.Paired.horizon membership h hh

end Persist.Horizon.Reader
