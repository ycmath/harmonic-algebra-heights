import Mathlib

noncomputable section
namespace Persist.Horizon.Audit.Cone
open MvPolynomial
open scoped Classical
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000

def face {ι : Type} (J : Finset ι) : MvPolynomial ι ℝ →ₐ[ℝ] MvPolynomial ι ℝ :=
  MvPolynomial.aeval (fun i => if i ∈ J then X i else 0)

structure Frame (A : Type) [CommRing A] [Algebra ℝ A]
    (ι : Type) [Fintype ι] (a : ℕ) where
  φ : A →ₐ[ℝ] MvPolynomial ι ℝ
  inj : Function.Injective φ
  e : ι → ℕ
  pos : ∀ i, 0 < e i
  J : Finset ι
  count : J.card = a
  present : ∀ i ∉ J, (X i : MvPolynomial ι ℝ)^(e i) ∈ φ.range
  clear : ∀ i ∈ J, ∃ b : A, φ b ≠ 0 ∧
             ∀ m : ℕ, φ b * ((X i : MvPolynomial ι ℝ)^(e i))^m ∈ φ.range
  collapse : ∀ b : A, ∃ c : ℝ, face J (φ b) = C c

/-- The ring-theoretic predicate is independent of any grading, scalar
    extension or harmonic presentation. Repetitions among the fractions
    are allowed. -/
def Cleared (A : Type) [CommRing A] [IsDomain A] (r : ℕ) : Prop :=
  ∃ F : Fin r → FractionRing A,
    (∀ i, IsAlmostIntegral A (F i)) ∧
    IsNoetherianRing (Algebra.adjoin A (Set.range F))

end Persist.Horizon.Audit.Cone
