import PersDimBasis
import PersTower

/-! Factor counts and direction separation over the integral coefficient ring. -/
noncomputable section
namespace Persist
open Reeve GeoJoin Polynomial
open scoped Classical
set_option maxHeartbeats 2000000

variable {n m : ℕ} {B D : BiPoly}

theorem bn_zero (a b : ℕ) (h : 0<a) : (bn a b).coeff 0 = 1 := by
  simp [bn,Ne.symm h.ne']

theorem bn_ne (a b : ℕ) (h : 0<a) : bn a b ≠ 0 := by
  intro he
  have hu := bn_zero a b h
  simp [he] at hu

end Persist
