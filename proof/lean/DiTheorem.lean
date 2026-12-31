import DiBundle
import HdTail

noncomputable section
namespace Persist.CentralJoin
open GeoJoin Harmonic Finset Growth
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 250000

open Growth.Parity

/-- A full-dimensional IDP simplex with primitive integral facet
    inequalities at level one, unique interior lattice point the origin,
    no free-join image and both actual obstructions equal to y. -/
def Realizes (P : Body) (d y : ℕ) : Prop :=
  Simple P ∧ GeoJoin.idp P ∧ dim P=d ∧ UnitWalls P ∧
  (∀ x, Extension.Center P 1 x ↔ x=0) ∧ Unsplittable P ∧
  NoFreeJoin P ∧ Exhibits P y y

variable {m e z l k : ℕ} {f : ℕ → ℤ}

end Persist.CentralJoin
