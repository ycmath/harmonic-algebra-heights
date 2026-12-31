import ExtractMap

noncomputable section
namespace Persist.Horizon.Audit.Cone
open MvPolynomial
open scoped Classical ENat
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000

namespace Boundary
variable {A ι : Type} [CommRing A] [Algebra ℝ A]
variable {S T : Finset ι} (φ : A →ₐ[ℝ] Mult ι)

/-- Kill exactly the named bad variables and leave the height
    variable alone until the last step. -/
def dropAxes (S : Finset ι) : Mult ι →ₐ[ℝ] Mult ι :=
  aeval fun i => match i with
    | none => X none
    | some j => if j ∈ S then 0 else X (some j)

@[simp] lemma drop_none (S : Finset ι) : dropAxes S (X none) = X none :=
  aeval_X _ _

lemma drop_some (S : Finset ι) (j : ι) :
    dropAxes S (X (some j)) = if j ∈ S then 0 else X (some j) := aeval_X _ _

lemma drop_le (h : S ⊆ T) : (dropAxes T).comp (dropAxes S) = dropAxes T := by
  apply algHom_ext
  rintro (_|j)
  · rw [AlgHom.comp_apply,drop_none,drop_none]
  rw [AlgHom.comp_apply,drop_some]
  by_cases hj : j ∈ S
  · rw [if_pos hj,map_zero,drop_some,if_pos (h hj)]
  rw [if_neg hj]

lemma finish_drop (T : Finset ι) : (extract T).comp (dropAxes T) = extract T := by
  apply algHom_ext
  rintro (_|j)
  · rw [AlgHom.comp_apply,drop_none]
  rw [AlgHom.comp_apply,drop_some]
  by_cases hj : j ∈ T
  · simp [hj,extract,retain]
  rw [if_neg hj]

def cut (S : Finset ι) : Ideal A := RingHom.ker ((dropAxes S).comp φ)

instance cut_prime (S : Finset ι) : (cut φ S).IsPrime := RingHom.ker_isPrime _

lemma mem_cut (S : Finset ι) (x : A) : x ∈ cut φ S ↔ dropAxes S (φ x) = 0 := Iff.rfl

lemma cut_mono (h : S ⊆ T) : cut φ S ≤ cut φ T := by
  intro x hx
  have eq := (mem_cut φ S x).mp hx
  rw [mem_cut,←drop_le h,AlgHom.comp_apply,eq,map_zero]

lemma final_le (T : Finset ι) : cut φ T ≤ RingHom.ker ((extract T).comp φ) := by
  intro x hx
  have eq := (mem_cut φ T x).mp hx
  change extract T (φ x) = 0
  rw [←finish_drop T,AlgHom.comp_apply,eq,map_zero]

end Boundary
end Persist.Horizon.Audit.Cone
