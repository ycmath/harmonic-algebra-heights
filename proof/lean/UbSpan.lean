import UaKill

noncomputable section
namespace Persist.Harmonic.Half
open GeoJoin MvPolynomial Face
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 250000

variable {P Q R : Body} {n j k a b : ℕ}

lemma generate_map {S : Submodule ℝ (Form R)} (φ : Form P →ₗ[ℝ] Form R)
    (ho : ∀ F ∈ old P a j, φ F ∈ S) (hr : ∀ i, φ (rep P a j i) ∈ S)
    {F : Form P} (hf : F ∈ part P a j) : φ F ∈ S :=
  generate (S:=S.comap φ) (fun {x} hx => ho x hx) hr hf

end Persist.Harmonic.Half
