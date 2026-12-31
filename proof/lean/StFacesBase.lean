import PersTriangleSeries
import StHullPacket
import StIntrinsic
import StRefute

/-! Supporting vertex-index sets, including the empty and full face.
Inclusion of these sets carries the entire face poset of a polytope
even for a redundant finite presentation by lattice generators. -/
noncomputable section
namespace Persist.Extension
open GeoJoin Finset
open scoped Classical

def Center (P : Body) (m : ℕ) (x : Pt P) : Prop :=
  ∃ c : P.V → ℝ, (∀ i,0 < c i) ∧ (∑ i,c i) = m ∧
    ∀ j,(x j:ℝ) = ∑ i,c i * node P i j

end Persist.Extension
