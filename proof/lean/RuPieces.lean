import RhSeed

/-! The generators below a given height and the products of two
positive-height homogeneous pieces in a given bidegree. -/
noncomputable section
namespace Persist.Harmonic
open GeoJoin

def earlierPieces (P : Body) (N : ℕ) : Set (Big P) :=
  {U | ∃ n j : ℕ, n < N ∧ ∃ F ∈ part P n j, U = Polynomial.monomial n F}

def productsAt (P : Body) (N J : ℕ) : Set (Form P) :=
  {F | ∃ n₁ n₂ j₁ j₂ : ℕ, 0 < n₁ ∧ 0 < n₂ ∧ n₁+n₂=N ∧ j₁+j₂=J ∧
       ∃ G ∈ part P n₁ j₁, ∃ H ∈ part P n₂ j₂, F = G*H}

end Persist.Harmonic
