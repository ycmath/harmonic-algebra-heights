import VaAlgebra

noncomputable section
namespace Persist.Cap
open GeoJoin Harmonic Growth Finset
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 225000

/- The height of the extra apex is three, the base is doubled.
   The height-one pyramid chart on the base makes all fractional slices exact. -/

def mode (s : Bool) (x : ℝ) := if s then 0 < x else 0 ≤ x
def reach (P : Body) (s : Bool) (h : ℝ) (x : Pt P) :=
  ∃ c : P.V → ℝ, (∀ i,mode s (c i)) ∧ (∑ i,c i)=h ∧
    ∀ k, (x k : ℝ) = ∑ i,c i * node P i k

variable {P : Body} {s : Bool} {n : ℕ}
theorem site_reach (P : Body) (s : Bool) (n : ℕ) (x : Pt P) :
    sites s P n x ↔ reach P s (n:ℝ) x := by cases s <;> rfl

lemma mode_nonneg {x : ℝ} (h : mode s x) : 0 ≤ x := by
  unfold mode at h
  split at h
  · exact h.le
  exact h

end Persist.Cap
