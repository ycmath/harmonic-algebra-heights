import Realization

/-! Paper-specific bridge. One first moment on the actual set of sites
reads both intrinsic ring extrema and the dimension of the boundary
quotient. Only the class promise and the chosen prime are supplied. -/
noncomputable section
namespace Persist.Horizon.Audit
open GeoJoin Harmonic Growth CentralJoin Reader Cone Cone.Boundary
open scoped Classical ENat
set_option maxHeartbeats 1100000

theorem boundary_value {d a p : ℕ} {u : ℤ} (large : d+1 < p)
    (r : Moment.Answer d p u a) :
    ((-1 : ℤ)^(d+1) * u) % (p : ℤ) = ((d-a : ℕ) : ℤ) := by
  have h := r.1
  have e := (Int.ModEq.refl (n:=(p:ℤ)) (d:ℤ)).sub r.2.symm
  rw [show (d:ℤ)-((d:ℤ)+(-1:ℤ)^d*u) = (-1:ℤ)^(d+1)*u by ring] at e
  have ha : a ≤ d := by omega
  rw [Nat.cast_sub ha]
  exact (show _ % (p:ℤ) = ((d:ℤ) - a) % (p:ℤ) from e).trans
    (Int.emod_eq_of_lt (by omega) (by omega))

theorem read_intrinsic {P : Body} {d p : ℕ} (g : Family P) (hd : dim P = d)
    (hp : p.Prime) (large : d+1 < p) :
    let u := Moment.reading P (p-1)
    ∃ a, Realizes P d a ∧
         IsLeast {r | Cleared (algebra P) r} a ∧
         IsGreatest (principalHeights (algebra P)) (↑a+1) ∧
         (a:ℤ) = ((d:ℤ)+(-1:ℤ)^d*u) % (p:ℤ) ∧
         ∀ [Nonempty P.V],
           hypersurface (z P) = ↑(((-1:ℤ)^(d+1)*u % (p:ℤ)).toNat) := by
  obtain ⟨a,f⟩ := g.at_dim hd
  have o := observed g f.real
  have h := o.first p hp large
  have hb := h.1
  refine ⟨a, f.real,o.minimum,o.height,?_,?_⟩
  · have ht := h.2
    unfold Int.ModEq at ht
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at ht
    exact ht
  intro
  rw [boundary_value large h,Int.toNat_natCast]
  exact o.boundary.slice_dim

#print axioms read_intrinsic
end Persist.Horizon.Audit
