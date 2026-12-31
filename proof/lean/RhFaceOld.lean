import RhFace

/- Each face map preserves the span of products. In positive
   harmonic degree the two face images meet trivially modulo that
   span, by their two coordinate projections. -/
noncomputable section
namespace Persist.Harmonic.Face
open GeoJoin MvPolynomial
open scoped Classical
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000

variable {P Q : Body} {n j : ℕ}

theorem old_map (φ : Form P →ₐ[ℝ] Form Q)
    (hφ : ∀ {m k : ℕ} {F : Form P}, F ∈ part P m k → φ F ∈ part Q m k) :
    (old P n j).map φ.toLinearMap ≤ old Q n j := by
  rw [old,Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨u,v,k,l,hu,hv,hn,hj,F,hF,G,hG,rfl⟩,rfl⟩
  apply Submodule.subset_span
  exact ⟨u,v,k,l,hu,hv,hn,hj,φ F,hφ hF,φ G,hφ hG,map_mul φ F G⟩

theorem old_mem (φ : Form P →ₐ[ℝ] Form Q)
    (hφ : ∀ {m k : ℕ} {F : Form P}, F ∈ part P m k → φ F ∈ part Q m k)
    {F : Form P} (hF : F ∈ old P n j) : φ F ∈ old Q n j :=
  old_map φ hφ (Submodule.mem_map_of_mem hF)

end Persist.Harmonic.Face
