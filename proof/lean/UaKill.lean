import UaDual

noncomputable section
namespace Persist.Harmonic.Half
open GeoJoin MvPolynomial Face
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 250000

variable {P Q : Body} {n j : ℕ}

theorem on_generators {U : Type} [AddCommGroup U] [Module ℝ U]
    {s : Set U} {v : U →ₗ[ℝ] ℝ} (h : ∀ x ∈ s, v x=0)
    {F : U} (hf : F ∈ Submodule.span ℝ s) : v F=0 :=
  (Submodule.span_le (p:=LinearMap.ker v)).mpr (fun x hx => h x hx) hf

end Persist.Harmonic.Half
