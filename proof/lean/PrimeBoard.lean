import PrimeBoardDimension

/-! The radical quotient has the full coordinate dimension as soon as
the image contains a positive pure power on every coordinate. -/
noncomputable section
namespace Persist.Horizon.Audit.Cone
open MvPolynomial
open scoped Classical
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000

namespace BoardProof

theorem integral_powers {ι : Type} (B : Subalgebra ℝ (MvPolynomial ι ℝ))
    (e : ι → ℕ) (hp : ∀ i, 0 < e i)
    (hit : ∀ i, (X i : MvPolynomial ι ℝ)^e i ∈ B) :
    Algebra.IsIntegral B (MvPolynomial ι ℝ) := by
  constructor
  intro f
  induction f using MvPolynomial.induction_on with
  | C a =>
    let c : B := ⟨C a,B.algebraMap_mem a⟩
    exact isIntegral_algebraMap (x:=c)
  | add f g hf hg => exact hf.add hg
  | mul_X f i hf =>
    apply hf.mul
    apply IsIntegral.of_pow (hp i)
    let x : B := ⟨X i ^ e i,hit i⟩
    exact isIntegral_algebraMap (x:=x)

theorem quotient_dimension {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℝ A] [Algebra ℝ B] (ψ : A →ₐ[ℝ] B) (I : Ideal A)
    (h : I.radical = RingHom.ker ψ) :
    ringKrullDim (A ⧸ I) = ringKrullDim ψ.range := by
  calc
    ringKrullDim (A ⧸ I) = ringKrullDim (A ⧸ RingHom.ker ψ) := by
      rw [ringKrullDim_quotient,ringKrullDim_quotient,←h,PrimeSpectrum.zeroLocus_radical]
    _ = ringKrullDim ψ.range := ringKrullDim_eq_of_ringEquiv (Ideal.quotientKerEquivRange ψ).toRingEquiv

end BoardProof

theorem board {A ι : Type} [CommRing A] [Algebra ℝ A] [Fintype ι]
    (ψ : A →ₐ[ℝ] MvPolynomial ι ℝ) (e : ι → ℕ) (hp : ∀ i, 0 < e i)
    (hit : ∀ i, (MvPolynomial.X i : MvPolynomial ι ℝ)^e i ∈ ψ.range)
    (I : Ideal A) (h : I.radical = RingHom.ker ψ) :
    ringKrullDim (A ⧸ I) = ↑(Fintype.card ι) := by
  haveI := BoardProof.integral_powers ψ.range e hp hit
  have inj : Function.Injective (algebraMap ψ.range (MvPolynomial ι ℝ)) :=
    fun _ _ h => Subtype.ext h
  rw [BoardProof.quotient_dimension ψ I h,BoardProof.dimension_eq inj,
    MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field,
    zero_add,Nat.card_eq_fintype_card]

end Persist.Horizon.Audit.Cone
