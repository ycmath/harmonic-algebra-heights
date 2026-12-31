import Mathlib.Analysis.Convex.Intrinsic

/-! Two facts about segments in a relative interior. All topology here
is taken in the actual affine span. This includes the singleton case. -/
noncomputable section
namespace Persist.Growth.Relative
open Filter Topology AffineMap
set_option maxHeartbeats 1500000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set V} {x y : V}

theorem beyond (hx : x ∈ intrinsicInterior ℝ S) (hy : y ∈ S) :
    ∃ t : ℝ, 1 < t ∧ lineMap y x t ∈ S := by
  obtain ⟨z,hz,rfl⟩ := hx
  let f : ℝ → affineSpan ℝ S := fun t =>
    ⟨lineMap y z.val t,lineMap_mem _ (subset_affineSpan _ _ hy) z.property⟩
  have hc : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    change Continuous (fun t : ℝ => lineMap y z.val t)
    simp only [lineMap_apply_module]
    fun_prop
  have he : f 1 = z := Subtype.ext (lineMap_apply_one y z.val)
  have h : (Subtype.val ⁻¹' S : Set (affineSpan ℝ S)) ∈ 𝓝 (f 1) := by
    rw [he]
    exact mem_interior_iff_mem_nhds.mp hz
  have hf : ∀ᶠ t in 𝓝 (1 : ℝ), (f t).val ∈ S := hc.continuousAt.preimage_mem_nhds h
  have hg : ∀ᶠ t in 𝓝[>] (1 : ℝ), 1 < t := self_mem_nhdsWithin
  exact (hg.and (hf.filter_mono nhdsWithin_le_nhds)).exists

theorem towards (hs : Convex ℝ S) (hx : x ∈ intrinsicInterior ℝ S) (hy : y ∈ S)
    {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) : lineMap y x a ∈ intrinsicInterior ℝ S := by
  obtain ⟨z,hz,rfl⟩ := hx
  have hy' := subset_affineSpan ℝ S hy
  let w : affineSpan ℝ S := ⟨lineMap y z.val a,lineMap_mem _ hy' z.property⟩
  let g : affineSpan ℝ S → affineSpan ℝ S := fun u =>
    ⟨lineMap y u.val a⁻¹,lineMap_mem _ hy' u.property⟩
  have hc : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    simp only [lineMap_apply_module]
    fun_prop
  have he : g w = z := by
    apply Subtype.ext
    change lineMap y (lineMap y z.val a) a⁻¹ = z.val
    rw [lineMap_lineMap_right,inv_mul_cancel₀ ha.ne',lineMap_apply_one]
  have h : (Subtype.val ⁻¹' S : Set (affineSpan ℝ S)) ∈ 𝓝 (g w) := by
    rw [he]
    exact mem_interior_iff_mem_nhds.mp hz
  refine ⟨w,mem_interior_iff_mem_nhds.mpr ?_,rfl⟩
  apply Filter.mem_of_superset (hc.continuousAt.preimage_mem_nhds h)
  intro u hu
  have hu' : (g u).val ∈ S := hu
  have hm : lineMap y (g u).val a ∈ S := by
    rw [lineMap_apply_module]
    exact hs hy hu' (sub_nonneg.mpr hb) ha.le (sub_add_cancel _ _)
  change lineMap y (lineMap y u.val a⁻¹) a ∈ S at hm
  rw [lineMap_lineMap_right,mul_inv_cancel₀ ha.ne',lineMap_apply_one] at hm
  exact hm

end Persist.Growth.Relative
