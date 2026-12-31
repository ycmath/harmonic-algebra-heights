import RhFaceTarget
import RlCount
import RlSeparate

/- Choose a basis of first occurrences for P and a basis of all
forms for Q. The n,j grid is independent before restricting degrees. -/
noncomputable section
namespace Persist.Harmonic.Face
open GeoJoin MvPolynomial
open scoped Classical
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 240000

def ordinary (P : Body) (n j : ℕ) (i : Fin (rank P n j)) : Form P :=
  haveI := part_finite P n j
  (Module.finBasis ℝ (part P n j) i).val

lemma ordinary_mem (P : Body) (n j : ℕ) (i : Fin (rank P n j)) :
    ordinary P n j i ∈ part P n j := by
  haveI := part_finite P n j
  exact (Module.finBasis ℝ (part P n j) i).property

theorem ordinary_ind (P : Body) (n j : ℕ) : LinearIndependent ℝ (ordinary P n j) := by
  haveI := part_finite P n j
  exact (Module.finBasis ℝ (part P n j)).linearIndependent.map' (part P n j).subtype
    (LinearMap.ker_eq_bot.mpr (part P n j).injective_subtype)

def restrict (P : Body) (n j : ℕ) (t : Left P n j) : Flag.Index P :=
  ⟨t.1.val,t.2.1.val,t.2.2⟩

theorem restrict_inj (P : Body) (n j : ℕ) : Function.Injective (restrict P n j) := by
  rintro ⟨i,l,x⟩ ⟨k,m,y⟩ e
  have h : i=k := Fin.ext (congrArg (fun t : Flag.Index P => t.1) e)
  have h' : l=m := Fin.ext (congrArg (fun t : Flag.Index P => t.2.1) e)
  subst k; subst m
  simp [restrict] at e
  simp [e]

variable (P Q : Body) [Nonempty P.V] [Nonempty Q.V]

def first (n j : ℕ) (x : Left P n j) := Flag.f P x.1.val x.2.1.val x.2.2

def second (n j : ℕ) (x : Left P n j) : Right P Q n j x → Form Q :=
  ordinary Q (n-x.1.val) (j-x.2.1.val)

def functions (n j : ℕ) : Grid P Q n j → Form (fuse P Q) :=
  combine P Q (ordinary (fuse P Q) (n-1) (j-1)) (first P n j) (second P Q n j)

omit [Nonempty Q.V] in
theorem functions_ind (n j : ℕ) : LinearIndependent ℝ (functions P Q n j) := by
  unfold functions
  apply combine_ind (ordinary_ind ..)
  · exact (Flag.indep P).comp (restrict P n j) (restrict_inj P n j)
  intro x
  exact ordinary_ind ..

variable {P Q}

end Persist.Harmonic.Face
