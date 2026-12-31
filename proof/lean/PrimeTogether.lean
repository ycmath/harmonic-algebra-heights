import PrimeCriterion

noncomputable section
namespace Persist.Horizon.Audit.Cone.Boundary
open Polynomial
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 180000
open MvPolynomial
theorem combine {A ι κ : Type} [Fintype κ] [CommRing A] [Algebra ℝ A] [Fintype ι]
    (φ : A →ₐ[ℝ] MvPolynomial ι ℝ) (hi : Function.Injective φ)
    (e : ι → ℕ) (hp : ∀ i, 0 < e i) (z₀ : A)
    (shift : ∀ i, ∀ m : ℕ, φ z₀ * ((X i : MvPolynomial ι ℝ)^e i)^m ∈ φ.range)
    (ψ : A →ₐ[ℝ] MvPolynomial κ ℝ) (hz : ψ z₀ = 0)
    (hl : ∀ f, ψ f = 0 → ∃ n : ℕ, φ z₀ ∣ φ (f^n))
    (b : κ → ℕ) (hb : ∀ i, 0 < b i)
    (hit : ∀ i, (X i : MvPolynomial κ ℝ)^b i ∈ ψ.range) :
    hypersurface z₀ = ↑(Fintype.card κ) :=
  collapse_dim ψ b hb hit z₀ (contraction φ hi e hp z₀ shift ψ hz hl)

end Persist.Horizon.Audit.Cone.Boundary
