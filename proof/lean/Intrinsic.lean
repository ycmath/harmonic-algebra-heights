import Atlas
import AttachFrame
import AttachIso
import NoethFinal

/-! An application to the actual (ungraded) harmonic ring.
    All concepts on the left of the criterion are properties of an
    abstract integral domain. -/
noncomputable section
namespace Persist.Horizon.Audit.Cone
open GeoJoin Harmonic MvPolynomial
open scoped Classical
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000

open CentralJoin Growth Reader
variable {P Q : Body} {a b d e r : ℕ}

/-- The smallest number of almost integral fractions that must be
adjoined to obtain a Noetherian ring is the degree obstruction. -/
theorem repair (p : Family P) (h : Realizes P d a) :
    Cleared (algebra P) r ↔ a ≤ r := by
  letI := h.1.ne
  obtain ⟨c⟩ := atlas p h
  exact c.frame.criterion

theorem minimum (p : Family P) (h : Realizes P d a) :
    IsLeast {r : ℕ | Cleared (algebra P) r} a :=
  ⟨(repair p h).mpr le_rfl, fun _ g => (repair p h).mp g⟩

theorem intrinsic (p : Family P) :
    ∃! a : ℕ, Exhibits P a a ∧ IsLeast {r : ℕ | Cleared (algebra P) r} a := by
  obtain ⟨a,k⟩ := p.certified
  exact ⟨a,⟨k.real.2.2.2.2.2.2.2,minimum p k.real⟩,fun _ u => u.2.unique (minimum p k.real)⟩

/-- Does not assume that the isomorphism preserves k or even the
trivial versus positive grading. It does not require equal dimensions. -/
theorem invariant (p : Family P) (q : Family Q)
    (h : Realizes P d a) (g : Realizes Q e b)
    (σ : (algebra P) ≃+* (algebra Q)) : a = b := by
  apply Nat.le_antisymm
  · exact (repair p h).mp ((Cleared.equiv σ).mpr ((repair q g).mpr le_rfl))
  exact (repair q g).mp ((Cleared.equiv σ).mp ((repair p h).mpr le_rfl))

end Persist.Horizon.Audit.Cone
