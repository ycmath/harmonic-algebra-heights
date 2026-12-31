import JoinBase

/-! The ordinary evaluation spaces over the reals and the complex numbers. -/
noncomputable section
namespace GeoJoin
open Finset MvPolynomial
open scoped Classical
set_option maxHeartbeats 1800000

variable {Z : Body}

def realEvaluation (Z : Body) (n L : ℕ) : Submodule ℝ (Scene Z n → ℝ) where
  carrier := {f | ∃ P : MvPolynomial Z.A ℝ, P.totalDegree ≤ L ∧
      ∀ i : Scene Z n, MvPolynomial.eval (fun j => (i.val j:ℝ)) P = f i}
  zero_mem' := ⟨0,by simp,by simp⟩
  add_mem' := by
    rintro f g ⟨P,hP,hf⟩ ⟨Q,hQ,hg⟩
    refine ⟨P+Q,(MvPolynomial.totalDegree_add ..).trans (max_le hP hQ),?_⟩
    intro a;rw [map_add,hf,hg];rfl
  smul_mem' := by
    rintro r f ⟨P,hP,hf⟩
    refine ⟨MvPolynomial.C r*P,(MvPolynomial.totalDegree_mul ..).trans ?_,?_⟩
    · simpa using hP
    intro a;rw [map_mul,MvPolynomial.eval_C,hf];rfl

namespace ScalarExtension
variable {n L : ℕ}

theorem include_real {f : Scene Z n → ℝ} (h : f ∈ realEvaluation Z n L) :
    (fun i => (f i : ℂ)) ∈ degreeFiltration Z n L := by
  obtain ⟨P,hP,hf⟩ := h
  refine ⟨MvPolynomial.map Complex.ofRealHom P, ?_, ?_⟩
  · exact (show (MvPolynomial.map Complex.ofRealHom P).totalDegree ≤ P.totalDegree from
      Finset.sup_mono (support_map_subset _ P)).trans hP
  intro i
  have he := MvPolynomial.map_eval Complex.ofRealHom (fun j => (i.val j : ℝ)) P
  rw [hf] at he
  simpa only [Function.comp_def,Complex.ofRealHom_eq_coe,Complex.ofReal_intCast] using he.symm

/-- At integer inputs a real-linear functional on the coefficients acts
on the value of the polynomial by the same functional. -/
theorem component {f : Scene Z n → ℂ} (h : f ∈ degreeFiltration Z n L) (l : ℂ →ₗ[ℝ] ℝ) :
    (fun i => l (f i)) ∈ realEvaluation Z n L := by
  obtain ⟨P,hP,hf⟩ := h
  refine ⟨∑ m ∈ P.support, C (l (coeff m P)) * ∏ j, X j ^ m j, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro m hm
    have hd := (le_totalDegree hm).trans hP
    rw [Finsupp.sum_fintype _ _ (by simp)] at hd
    refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_C,zero_add]
    refine (totalDegree_finset_prod ..).trans ?_
    simpa only [totalDegree_X_pow] using hd
  intro i
  change _ = l (f i)
  rw [←hf,eval_eq' _ P,map_sum,map_sum]
  apply sum_congr rfl
  intro m _
  simp only [map_mul,eval_C,map_prod,map_pow,eval_X]
  have he : (∏ j, (i.val j : ℂ)^m j) = ((∏ j, (i.val j : ℝ)^m j : ℝ) : ℂ) := by
    simp only [Complex.ofReal_prod,Complex.ofReal_pow,Complex.ofReal_intCast]
  rw [he,mul_comm (coeff m P),←Complex.real_smul,map_smul,smul_eq_mul,mul_comm]

def splitValues (Z : Body) (n L : ℕ) : (degreeFiltration Z n L) ≃ₗ[ℝ] (realEvaluation Z n L × realEvaluation Z n L) where
  toFun f := (⟨fun i => (f.val i).re, component f.property Complex.reLm⟩,
              ⟨fun i => (f.val i).im, component f.property Complex.imLm⟩)
  invFun f := ⟨fun i => (f.1.val i : ℂ) + (f.2.val i : ℂ)*Complex.I, by
    convert (degreeFiltration Z n L).add_mem (include_real f.1.property)
      ((degreeFiltration Z n L).smul_mem Complex.I (include_real f.2.property)) using 1
    funext i
    exact congrArg (fun z : ℂ => (f.1.val i : ℂ) + z) (mul_comm (f.2.val i : ℂ) Complex.I)⟩
  left_inv f := Subtype.ext (funext fun i => Complex.re_add_im (f.val i))
  right_inv f := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      simp
    · apply Subtype.ext
      funext i
      simp
  map_add' f g := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      simp
    · apply Subtype.ext
      funext i
      simp
  map_smul' r f := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      simp [Complex.real_smul]
    · apply Subtype.ext
      funext i
      simp [Complex.real_smul]

end ScalarExtension

end GeoJoin
