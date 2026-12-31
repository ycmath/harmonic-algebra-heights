import ConeData
import ConeFrame

noncomputable section
namespace Persist.Horizon.Audit.Cone
open GeoJoin Harmonic MvPolynomial
open scoped Classical
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000
abbrev Mult (ι : Type) := MvPolynomial (Option ι) ℝ
variable {ι : Type}

/-- Positive shear; its inverse only needs to be defined over a field. -/
def shear (w : ι → ℕ) : Mult ι →ₐ[ℝ] Mult ι :=
  aeval (fun i => match i with
    | none => X none
    | some j => X none ^ w j * X (some j))

lemma shear_z (w : ι → ℕ) : shear w (X none) = X none := aeval_X _ _
lemma shear_i (w : ι → ℕ) (i : ι) :
    shear w (X (some i)) = X none ^ w i * X (some i) := aeval_X _ _

lemma shear_inj (w : ι → ℕ) : Function.Injective (shear w) := by
  let K := FractionRing (Mult ι)
  let j : Mult ι →ₐ[ℝ] K := IsScalarTower.toAlgHom ℝ (Mult ι) K
  have hi : Function.Injective j := IsFractionRing.injective (Mult ι) K
  let v : Option ι → K := fun i =>
    match i with
    | none => j (X none)
    | some i => j (X (some i)) / (j (X none))^w i
  let p : Mult ι →ₐ[ℝ] K := aeval v
  have h : p.comp (shear w) = j := by
    apply MvPolynomial.algHom_ext
    rintro (_|i)
    · rw [AlgHom.comp_apply,shear_z]
      exact aeval_X _ _
    have h₀ : j (X none) ≠ 0 := (map_ne_zero_iff j hi).mpr (X_ne_zero _)
    rw [AlgHom.comp_apply,shear_i,map_mul,map_pow]
    change aeval v (X none) ^ w i * aeval v (X (some i)) = _
    rw [aeval_X,aeval_X]
    exact mul_div_cancel₀ _ (pow_ne_zero _ h₀)
  intro f g e
  apply hi
  rw [← h,AlgHom.comp_apply,AlgHom.comp_apply,e]

def inflate (d : ℕ) : Polynomial (MvPolynomial ι ℝ) →ₐ[ℝ] Mult ι :=
  (optionEquivLeft ℝ ι).symm.toAlgHom.comp
    ((Polynomial.expand (MvPolynomial ι ℝ) d).restrictScalars ℝ)

lemma inflate_inj {d : ℕ} (hd : 0 < d) : Function.Injective (inflate (ι:=ι) d) :=
  (optionEquivLeft ℝ ι).symm.injective.comp (Polynomial.expand_injective hd)

lemma inflate_mono (d n : ℕ) (f : MvPolynomial ι ℝ) :
    inflate d (Polynomial.monomial n f) = rename some f * X none ^ (n*d) := by
  change (optionEquivLeft ℝ ι).symm (Polynomial.expand _ _ _) = _
  rw [Polynomial.expand_monomial,← Polynomial.C_mul_X_pow_eq_monomial,
      map_mul,map_pow,optionEquivLeft_symm_X]
  congr 1
  apply (optionEquivLeft ℝ ι).injective
  rw [AlgEquiv.apply_symm_apply]
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => rw [map_add,map_add,map_add,hf,hg]
  | mul_X f i ih => rw [map_mul,map_mul,map_mul,rename_X,optionEquivLeft_X_some,ih]

end Persist.Horizon.Audit.Cone
