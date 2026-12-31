import RkBottom

noncomputable section
namespace Persist.Harmonic.Half
open GeoJoin MvPolynomial Face
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 250000

/- A lift and coefficient test for the existing, actual indecomposables. -/
variable {P : Body} {h h' i j : ℕ} {F : Form P}

abbrev Seats (P : Body) (h j : ℕ) := Fin (genCount P h j)
def basis (P : Body) (h j : ℕ) : Module.Basis (Seats P h j) ℝ (Gen P h j) :=
  haveI := part_finite P h j
  Module.finBasis ℝ (Gen P h j)

def repr (P : Body) (h j : ℕ) (r : Seats P h j) : part P h j :=
  Classical.choose ((relations P h j).mkQ_surjective (basis P h j r))

def rep (P : Body) (h j : ℕ) (r : Seats P h j) : Form P := (repr P h j r).val

lemma mk_repr (r : Seats P h j) :
    (relations P h j).mkQ (repr P h j r) = basis P h j r :=
  Classical.choose_spec ((relations P h j).mkQ_surjective (basis P h j r))

lemma rep_mem (P : Body) (h j : ℕ) (r : Seats P h j) :
    rep P h j r ∈ part P h j := (repr P h j r).property

lemma generate {S : Submodule ℝ (Form P)} (ho : old P h j ≤ S)
    (hr : ∀ i, rep P h j i ∈ S) : part P h j ≤ S := by
  intro F hf
  let x : part P h j := ⟨F,hf⟩
  let m := (relations P h j).mkQ
  let c := (basis P h j).repr (m x)
  let y := ∑ r, c r • repr P h j r
  have hy : m y = m x := by
    simp only [y,map_sum,map_smul,m,mk_repr]
    exact (basis P h j).sum_repr _
  have hz : x-y ∈ relations P h j := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change m (x-y)=0
    rw [map_sub,hy,sub_self]
  have hu : y.val ∈ S := by
    change (part P h j).subtype y ∈ S
    rw [show y = ∑ r, c r • repr P h j r from rfl,map_sum]
    exact Submodule.sum_mem _ fun r _ => by rw [map_smul];exact S.smul_mem _ (hr r)
  have hv : F-y.val ∈ S := ho hz
  simpa only [sub_add_cancel] using S.add_mem hv hu

def read (P : Body) (h j : ℕ) (r : Seats P h j) : part P h j →ₗ[ℝ] ℝ :=
  ((basis P h j).coord r).comp (relations P h j).mkQ

def lens (P : Body) (h j : ℕ) (r : Seats P h j) : Form P →ₗ[ℝ] ℝ :=
  ((read P h j r).exists_extend.choose).comp (homogeneousComponent j)

lemma lens_mem (r : Seats P h j) (hf : F ∈ part P h j) :
    lens P h j r F = read P h j r ⟨F,hf⟩ := by
  rw [lens,LinearMap.comp_apply,homogeneousComponent_of_mem hf.1,if_pos rfl]
  exact LinearMap.congr_fun ((read P h j r).exists_extend.choose_spec) ⟨F,hf⟩

lemma lens_rep (r s : Seats P h j) :
    lens P h j r (rep P h j s) = if r=s then 1 else 0 := by
  rw [lens_mem _ (rep_mem ..)]
  change read P h j r (repr P h j s) = _
  rw [read,LinearMap.comp_apply,mk_repr]
  simp [Module.Basis.coord_apply,Finsupp.single_apply,eq_comm]

lemma lens_old (r : Seats P h j) (hf : F ∈ old P h j) :
    lens P h j r F = 0 := by
  rw [lens_mem _ (old_le P h j hf),read,LinearMap.comp_apply]
  have hz : (relations P h j).mkQ ⟨F,old_le P h j hf⟩ = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hf
  rw [hz,map_zero]

end Persist.Harmonic.Half
