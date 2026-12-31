import RhFaceOld

/- The two inclusions and projections induce maps on generator
   quotients. In positive harmonic degree the projections are a left
   inverse. Spanning modulo products gives the converse. -/
noncomputable section
namespace Persist.Harmonic.Face
open GeoJoin
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 210000

variable {P Q : Body} {n j : ℕ}

abbrev relations (P : Body) (n j : ℕ) := (old P n j).submoduleOf (part P n j)
abbrev Gen (P : Body) (n j : ℕ) := ↥(part P n j) ⧸ relations P n j

def induced (n j : ℕ) (φ : Form P →ₐ[ℝ] Form Q)
    (hφ : ∀ {m k : ℕ} {F : Form P}, F ∈ part P m k → φ F ∈ part Q m k) :
    Gen P n j →ₗ[ℝ] Gen Q n j :=
  (relations P n j).mapQ (relations Q n j)
    ((φ.toLinearMap.domRestrict (part P n j)).codRestrict (part Q n j)
      (fun f => hφ f.property)) (fun _ hf => old_mem φ hφ hf)

end Persist.Harmonic.Face
