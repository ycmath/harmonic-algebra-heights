import JnInside

/-! Closed and open layers of a tilted lattice tetrahedron. The
corrections read the same residue word in opposite directions. -/
noncomputable section
namespace Persist.Fan
open GeoJoin Reeve Finset

open scoped Classical
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 170000

structure Data where
  M : ℕ
  u : ℕ
  v : ℕ
  hm : 3 ≤ M
  hu : 0 < u
  hv : 0 < v
  huv : u+v<M
  hjoint : Nat.Coprime (Nat.gcd u v) M

theorem Data.pos (d : Data) : 0 < d.M := by have := d.hm;omega

variable {M : ℕ}

end Persist.Fan
