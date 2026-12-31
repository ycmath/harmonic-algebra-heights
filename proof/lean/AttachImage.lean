import AttachCost

noncomputable section
namespace Persist.Horizon.Audit.Cone
open GeoJoin Harmonic MvPolynomial
open scoped Classical
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000

open Finset
variable {ι : Type} [Fintype ι]

lemma shear_term (e : ι → ℕ) (α : ι →₀ ℕ) (c : ℝ) :
    shear (tick e) (rename some (monomial α c)) =
      rename some (monomial α c) * X none ^ weight e α := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),map_mul,map_prod,
    map_mul,map_prod,rename_C,shear,aeval_C,weight,← Finset.prod_pow_eq_pow_sum]
  change C c * _ = C c * _ * _
  rw [mul_assoc,←prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [map_pow,map_pow,rename_X,aeval_X,pow_mul]
  exact (mul_pow _ _ _).trans (mul_comm _ _)

def bad (J : Finset ι) := J.image some

omit [Fintype ι] in
@[simp] lemma zero_good (J : Finset ι) : none ∉ bad J := by simp [bad]

omit [Fintype ι] in
@[simp] lemma in_bad (i : ι) (J : Finset ι) : some i ∈ bad J ↔ i ∈ J := by simp [bad]

lemma select_term (J : Finset ι) (α : ι →₀ ℕ) (c : ℝ) (h : ∀ i ∈ J, α i=0) :
    ∃ t : ℝ, face (bad J) (rename some (monomial α c)) = C t := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),map_mul,map_prod,
    map_mul,map_prod,rename_C,show face (bad J) (C c) = C c from (face (bad J)).commutes c]
  have hm (i : ι) : ∃ v : ℝ,
      face (bad J)
          ((rename some) ((X i : MvPolynomial ι ℝ)^α i)) =
          (C v : Mult ι) := by
    rw [map_pow,map_pow,rename_X,face,aeval_X]
    by_cases hu : α i=0
    · exact ⟨1,by rw [hu,pow_zero,map_one]⟩
    have hi : some i ∉ bad J := fun hh => hu (h i ((in_bad _ _).mp hh))
    exact ⟨0,by rw [if_neg hi,zero_pow hu,map_zero]⟩
  choose v hv using hm
  refine ⟨c*∏ i,v i,?_⟩
  rw [map_mul,map_prod]
  exact congrArg (C c * ·) (prod_congr rfl fun i _ => hv i)
end Persist.Horizon.Audit.Cone
