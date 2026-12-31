import PersSums

/-!
Intrinsic affine dimension and a choice of independent vertices.  The
chosen vertices need not be all the listed points.  In particular repeated
points, redundant generators, and lower-dimensional embeddings are allowed.
-/
noncomputable section
namespace Persist
open GeoJoin Finset
open scoped Classical
set_option maxHeartbeats 1400000

def dim (P : Body) : ℕ := Module.finrank ℝ (vectorSpan ℝ (Set.range (node P)))

theorem dim_valid {P : Body} (hp : Valid P) : dim P = Fintype.card P.A :=
  hp.ind.finrank_vectorSpan hp.count

namespace Dimension

variable {I J S : Type}

variable {P Q : Body}

end Dimension
end Persist
