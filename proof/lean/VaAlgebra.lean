import VaParts

noncomputable section
namespace Persist.Harmonic.Stack
open GeoJoin MvPolynomial Face
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 250000

variable {σ : Type}
abbrev cut (a : ℕ) : Mp (Option σ) →ₗ[ℝ] Mp σ :=
  (Polynomial.lcoeff (Mp σ) a).restrictScalars ℝ |>.comp (optionEquivLeft ℝ σ).toLinearMap

def put (a : ℕ) : Mp σ →ₗ[ℝ] Mp (Option σ) :=
  (LinearMap.mul ℝ _ ((X none : Mp (Option σ))^a)).comp (rename some).toLinearMap

lemma put_eq (a : ℕ) (F : Mp σ) :
    put a F = X (none:Option σ)^a * rename some F := rfl

lemma expand_some (F : Mp σ) :
    optionEquivLeft ℝ σ (rename some F) = Polynomial.C F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add f g h k => rw [map_add,map_add,h,k,map_add]
  | mul_X f i h => rw [map_mul,map_mul,h,rename_X,optionEquivLeft_X_some,map_mul]

lemma expand_put (a : ℕ) (F : Mp σ) :
    optionEquivLeft ℝ σ (put a F) = Polynomial.monomial a F := by
  rw [put_eq,map_mul,map_pow,optionEquivLeft_X_none,expand_some,mul_comm,
    Polynomial.C_mul_X_pow_eq_monomial]

lemma put_mono (a : ℕ) (u : σ →₀ ℕ) (z : ℝ) :
    put a (monomial u z) = monomial (u.optionElim a) z := by
  apply (optionEquivLeft ℝ σ).injective
  rw [expand_put,optionEquivLeft_monomial]
  simp

variable [Fintype σ]
theorem dual_column (F : Mp (Option σ)) (a : ℕ) (G : Mp σ) :
    Moments.test F (put a G) = (a.factorial:ℝ) * Moments.test (cut a F) G := by
  induction G using MvPolynomial.induction_on' with
  | add f g h k => rw [map_add,map_add,h,k,map_add,mul_add]
  | monomial u z =>
    have hu : (monomial u z : Mp σ) = z • monomial u 1 := by
      rw [smul_monomial,smul_eq_mul,mul_one]
    rw [hu,map_smul,map_smul,map_smul,put_mono,Moments.test_monomial,Moments.test_monomial,
      smul_eq_mul,smul_eq_mul]
    change _ = _ * (_ * (_ * coeff u ((optionEquivLeft ℝ σ F).coeff a)))
    rw [optionEquivLeft_coeff_coeff,Moments.fac,Fintype.prod_option]
    simp [Moments.fac]
    ring

end Persist.Harmonic.Stack
