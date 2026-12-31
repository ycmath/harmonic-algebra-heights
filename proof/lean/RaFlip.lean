import PersBase
import Mathlib.Algebra.Polynomial.Bivariate

/- Variable transposition. The outer variable is the dilation variable
   in all inherited polynomials. Degrees here refer to harmonic degree. -/
noncomputable section
namespace Persist.Growth
open Reeve Polynomial
set_option maxHeartbeats 950000

def flip : BiPoly →+* BiPoly := (Bivariate.swap (R := ℤ)).toRingEquiv.toRingHom

@[simp] theorem flip_CX : flip (C X) = X := Bivariate.swap_X
@[simp] theorem flip_X : flip X = C X := Bivariate.swap_Y
@[simp] theorem flip_CC (a : ℤ) : flip (C (C a)) = C (C a) := Bivariate.swap_C_C a

theorem flip_coeff (F : BiPoly) (i j : ℕ) :
    ((flip F).coeff i).coeff j = (F.coeff j).coeff i := by
  induction F using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add,coeff_add,coeff_add,coeff_add,coeff_add,hp,hr]
  | monomial n p =>
    induction p using Polynomial.induction_on' with
    | add p r hp hr => rw [map_add,map_add,coeff_add,coeff_add,coeff_add,coeff_add,hp,hr]
    | monomial m a =>
      change ((Bivariate.swap (monomial n (monomial m a))).coeff i).coeff j = _
      rw [Bivariate.swap_monomial_monomial]
      by_cases hi : m = i <;> by_cases hj : n = j <;> simp [coeff_monomial,hi,hj]

@[simp] theorem flip_flip (F : BiPoly) : flip (flip F) = F := by
  ext i j
  rw [flip_coeff,flip_coeff]

theorem flip_injective : Function.Injective flip := fun _ _ h => by
  simpa only [flip_flip] using congrArg flip h

@[simp] theorem flip_ne {F : BiPoly} : flip F ≠ 0 ↔ F ≠ 0 :=
  (map_ne_zero_iff flip flip_injective)

def qdeg (F : BiPoly) : ℕ := (flip F).natDegree

theorem qdeg_mul {F G : BiPoly} (hf : F ≠ 0) (hg : G ≠ 0) :
    qdeg (F*G) = qdeg F + qdeg G := by
  rw [qdeg,map_mul,natDegree_mul (flip_ne.mpr hf) (flip_ne.mpr hg)]
  rfl

end Persist.Growth
