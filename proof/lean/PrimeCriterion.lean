import PrimeBoard
import PrincipalClear

noncomputable section
namespace Persist.Horizon.Audit.Cone
open MvPolynomial
open scoped Classical
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000

namespace Boundary

theorem contraction {A ι κ : Type} [CommRing A] [Algebra ℝ A] [Fintype ι]
    (φ : A →ₐ[ℝ] MvPolynomial ι ℝ) (hi : Function.Injective φ)
    (e : ι → ℕ) (hp : ∀ i, 0 < e i) (z₀ : A)
    (shift : ∀ i, ∀ m : ℕ, φ z₀ * ((X i : MvPolynomial ι ℝ)^e i)^m ∈ φ.range)
    (ψ : A →ₐ[ℝ] MvPolynomial κ ℝ) (hz : ψ z₀ = 0)
    (hl : ∀ f, ψ f = 0 → ∃ n : ℕ, φ z₀ ∣ φ (f^n)) :
    (Ideal.span {z₀}).radical = RingHom.ker ψ := by
  apply le_antisymm
  · have hx : Ideal.span {z₀} ≤ RingHom.ker ψ :=
      (Ideal.span_singleton_le_iff_mem _).mpr hz
    exact (Ideal.radical_mono hx).trans_eq (RingHom.ker_isPrime ψ).isRadical.radical
  intro f hf
  obtain ⟨n,hn⟩ := hl f hf
  obtain ⟨m,hm⟩ := contract φ hi e hp z₀ shift (f^n) hn
  exact ⟨n*m,by rw [pow_mul]; exact hm⟩

def hypersurface {A : Type} [CommRing A] (z₀ : A) :=
    ringKrullDim (A ⧸ Ideal.span {z₀})

lemma collapse_dim {A κ : Type} [CommRing A] [Algebra ℝ A] [Fintype κ]
    (ψ : A →ₐ[ℝ] MvPolynomial κ ℝ) (e : κ → ℕ) (hp : ∀ i, 0 < e i)
    (hit : ∀ i, (X i : MvPolynomial κ ℝ)^e i ∈ ψ.range)
    (z₀ : A) (h : (Ideal.span {z₀}).radical = RingHom.ker ψ) :
    hypersurface z₀ = ↑(Fintype.card κ) := board ψ e hp hit _ h

end Boundary
end Persist.Horizon.Audit.Cone
