import UaDual

noncomputable section
namespace Persist.Harmonic.Half
open GeoJoin MvPolynomial Face
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 250000

theorem dual_count {P : Body} {n j : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (w : I → Form P) (v : I → Form P →ₗ[ℝ] ℝ)
    (ht : part P n j = old P n j ⊔ Submodule.span ℝ (Set.range w))
    (hk : ∀ i, ∀ {F : Form P}, F ∈ old P n j → v i F=0)
    (hd : ∀ i k, v i (w k)=if i=k then 1 else 0) :
    genCount P n j = Fintype.card I := by
  have h (c : I → ℝ) (he : (∑ i,c i • w i) ∈ old P n j) : ∀ i, c i=0 := by
    intro i
    simpa [map_sum,hd] using hk i he
  rw [←Nat.card_eq_fintype_card]
  apply Profile.addition w ht
  · apply Submodule.disjoint_def.mpr
    intro F hu hx
    obtain ⟨c,he⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
    rw [←he] at hu ⊢
    simp [h c hu]
  apply Fintype.linearIndependent_iff.mpr
  intro c he
  exact h c (by rw [he];exact Submodule.zero_mem _)

end Persist.Harmonic.Half
