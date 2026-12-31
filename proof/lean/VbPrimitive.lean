import VbShape

noncomputable section
namespace Persist.Cap
open GeoJoin Harmonic Growth Finset
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 225000

open Growth.Parity
variable {P : Body}

/-- No nontrivial integral translation-dilation of another lattice simplex. -/
def Primitive (P : Body) : Prop :=
  ∀ m : ℕ, (∀ v w i, (m:ℤ) ∣ P.mat v i - P.mat w i) → m=1

end Persist.Cap
