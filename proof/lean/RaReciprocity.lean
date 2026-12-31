import RaJoin
import TorusCore

/- The regular-point definition of reciprocity and its formulation on a simplex. -/
noncomputable section
namespace Persist.Growth
open GeoJoin Polynomial
open Reeve (BiPoly GradedSeries)
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000

def Matches (d : ℕ) (F G : GradedSeries) : Prop :=
  ∀ t q u v : ℂ, t ≠ 0 → q ≠ 0 → Value F t q u → Value G t⁻¹ q⁻¹ v →
    q^d*u = (-1:ℂ)^(d+1)*v

def GradedReciprocity (P : Body) : Prop :=
  RationalAt false P ∧ RationalAt true P ∧
    Matches (dim P) (series true P) (series false P)

variable {P : Body}

theorem on_simplex (hp : Simple P) (hE : RationalAt false P) (hI : RationalAt true P) :
    GradedReciprocity P ↔ Reciprocal P := by
  constructor
  · rintro ⟨_,_,h⟩
    rw [closed] at h
    exact ⟨_,actual_open hp,h⟩
  · rintro ⟨I,hi,h⟩
    refine ⟨hE,hI,?_⟩
    rw [closed,←(scene_of_open hp hi).unique (model _ _)]
    exact h

end Persist.Growth
