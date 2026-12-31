import JnGeoSplit
import StFacesBase
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-! Actual interior lattice points in the ambient real normed vector
space. The full-dimensional affine simplex basis identifies its interior
with the strictly positive barycentric coefficients. -/
noncomputable section
namespace Persist.Layers
open GeoJoin Finset Extension
open scoped Classical
set_option maxHeartbeats 2200000

theorem interior_center (P : Body) (hs : Simple P) (n : ℕ) (hn : 0 < n) (x : Pt P) :
    (fun j => (x j : ℝ)) ∈
      interior ((fun y => (n:ℝ) • y) '' convexHull ℝ (Set.range (node P))) ↔
      Extension.Center P n x := by
  let b : AffineBasis P.V ℝ (P.A → ℝ) := ⟨node P,hs.ind,hs.full⟩
  have h : (0:ℝ) < n := by exact_mod_cast hn
  let f : (P.A → ℝ) ≃ₜ (P.A → ℝ) := Homeomorph.smulOfNeZero (n:ℝ) h.ne'
  change (fun j => (x j : ℝ)) ∈ interior (f '' convexHull ℝ (Set.range b)) ↔ _
  rw [←f.image_interior,b.interior_convexHull]
  constructor
  · rintro ⟨y,hy,he⟩
    change ∀ i, 0 < b.coord i y at hy
    change (n:ℝ) • y = (fun j => (x j:ℝ)) at he
    refine ⟨fun i => (n:ℝ) * b.coord i y,fun i => mul_pos h (hy i),?_,?_⟩
    · rw [←mul_sum,b.sum_coord_apply_eq_one,mul_one]
    intro j
    have hc := b.affineCombination_coord_eq_self y
    rw [affineCombination_eq_linear_combination _ _ _ (b.sum_coord_apply_eq_one y)] at hc
    have hu : ∑ i,b.coord i y * node P i j = y j := by
      simpa only [sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hc j
    simp only [mul_assoc,←mul_sum,hu]
    exact (congrFun he j).symm
  rintro ⟨w,hw,hw',he⟩
  let u := fun i => w i / (n:ℝ)
  have hu : ∑ i,u i=1 := by simp only [u,←sum_div,hw',div_self h.ne']
  let y := univ.affineCombination ℝ b u
  refine ⟨y,?_,?_⟩
  · intro i
    change 0 < b.coord i y
    rw [show b.coord i y = u i from b.coord_apply_combination_of_mem (mem_univ _) hu]
    exact div_pos (hw i) h
  change (n:ℝ) • y = (fun j => (x j:ℝ))
  funext j
  simp only [y,affineCombination_eq_linear_combination _ _ _ hu,Pi.smul_apply,smul_eq_mul,
    sum_apply,he,mul_sum]
  apply sum_congr rfl
  intro i _
  change (n:ℝ)*(w i/n*node P i j) = w i*node P i j
  field_simp

end Persist.Layers
