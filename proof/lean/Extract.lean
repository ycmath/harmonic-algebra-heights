import AttachFrame

noncomputable section
namespace Persist.Horizon.Audit.Cone
open GeoJoin Harmonic MvPolynomial
open scoped Classical
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000

open Finset
variable {ι : Type} [Fintype ι]

namespace Boundary
abbrev Kept (J : Finset ι) := {i : ι // i ∉ J}
def retain (J : Finset ι) (x : Option ι) : MvPolynomial (Kept J) ℝ :=
  match x with
  | none => 0
  | some i => if h : i ∈ J then 0 else X ⟨i,h⟩
def extract (J : Finset ι) : Mult ι →ₐ[ℝ] MvPolynomial (Kept J) ℝ := aeval (retain J)
def back (J : Finset ι) : MvPolynomial (Kept J) ℝ →ₐ[ℝ] Mult ι :=
  rename (fun i : Kept J => some i.val)
def proj (J : Finset ι) : Mult ι →ₐ[ℝ] Mult ι := (back J).comp (extract J)

variable {J : Finset ι} {e : ι → ℕ}
omit [Fintype ι] in
@[simp] lemma extract_zero (J : Finset ι) : extract J (X none) = 0 :=
  aeval_X _ _

omit [Fintype ι] in
lemma stay {i : ι} (h : i ∉ J) : proj J (X (some i)) = X (some i) := by
  rw [proj,AlgHom.comp_apply,extract,aeval_X]
  simp [back,retain,h]

omit [Fintype ι] in
lemma extract_i (i : Kept J) : extract J (X (some i.val)) = X i := by
  simp [extract,retain,i.property]

omit [Fintype ι] in
@[simp] lemma proj_zero (J : Finset ι) : proj J (X none) = 0 := by
  rw [proj,AlgHom.comp_apply,extract_zero,map_zero]

omit [Fintype ι] in
lemma fix_term {α : ι →₀ ℕ} (h : ∀ i ∈ J, α i=0) (c : ℝ) :
    proj J (rename some (monomial α c)) = rename some (monomial α c) := by
  rw [monomial_eq,Finsupp.prod,map_mul,map_mul,map_prod,map_prod,rename_C,
    show proj J (C c) = C c from (proj J).commutes c]
  congr 1
  apply prod_congr rfl
  intro i hi
  rw [map_pow,rename_X,map_pow,stay (fun e => Finsupp.mem_support_iff.mp hi (h i e))]

end Boundary
end Persist.Horizon.Audit.Cone
