import RjRelativeLine
import RjRows

/-! The relative-interior interpretation of strict weights is valid for
every nonempty finite presentation. In particular the affine span may be
proper, the generators may repeat, and the intrinsic dimension may be zero. -/
noncomputable section
namespace Persist.Growth
open GeoJoin Extension Finset Filter Topology AffineMap
open scoped Classical
set_option maxHeartbeats 2000000

namespace Relative
variable {P : Body} {n : ℕ}

def hull (P : Body) (n : ℕ) : Set (P.A → ℝ) :=
  (fun y => (n : ℝ) • y) '' convexHull ℝ (Set.range (node P))

theorem convex (P : Body) (n : ℕ) : Convex ℝ (hull P n) :=
  (convex_convexHull ℝ (Set.range (node P))).linear_image
    ((n : ℝ) • (LinearMap.id : (P.A → ℝ) →ₗ[ℝ] (P.A → ℝ)))

theorem weights (P : Body) (hn : 0 < n) (x : P.A → ℝ) :
    x ∈ hull P n ↔ ∃ w : P.V → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = n ∧
      ∑ i, w i • node P i = x := by
  have h : 0 < (n : ℝ) := by exact_mod_cast hn
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨w,hw,hs,rfl⟩ := (hull_weights P _).mp hz
    exact ⟨fun i => (n : ℝ) * w i,fun i => mul_nonneg h.le (hw i),
      by rw [←mul_sum,hs,mul_one],by simp only [mul_smul,smul_sum]⟩
  rintro ⟨w,hw,hs,rfl⟩
  refine ⟨_,(hull_weights P _).mpr ⟨fun i => (n : ℝ)⁻¹ * w i,
    fun i => mul_nonneg (inv_nonneg.mpr h.le) (hw i),
    by rw [←mul_sum,hs,inv_mul_cancel₀ h.ne'],rfl⟩,?_⟩
  simp only [mul_smul,←smul_sum,smul_inv_smul₀ h.ne']

theorem interpolate (P : Body) {u v : P.V → ℝ} {n : ℕ}
    (hu : ∑ i, u i = (n:ℝ)) (hv : ∑ i, v i = (n:ℝ)) (t : ℝ) :
    (∑ i, ((1-t) * u i + t * v i)) = (n : ℝ) ∧
    ∑ i, ((1-t) * u i + t * v i) • node P i =
      lineMap (∑ i, u i • node P i) (∑ i, v i • node P i) t := by
  constructor
  · rw [sum_add_distrib,←mul_sum,←mul_sum,hu,hv]
    ring
  · simp only [lineMap_apply_module,add_smul,mul_smul,sum_add_distrib,smul_sum]

/-- Relative interior gives a short extension of the segment from the
mean of all generators. Conversely, strict weights permit extending the
segment from an arbitrary relative interior point. -/
theorem positive_weights (P : Body) [Nonempty P.V] (hn : 0 < n) (x : P.A → ℝ) :
    x ∈ intrinsicInterior ℝ (hull P n) ↔
    ∃ w : P.V → ℝ, (∀ i, 0 < w i) ∧ (∑ i, w i) = n ∧ ∑ i, w i • node P i = x := by
  constructor
  · intro hx
    let u : P.V → ℝ := fun _ => (n : ℝ) / Fintype.card P.V
    have hu (i : P.V) : 0 < u i := by
      unfold u
      positivity
    have hs : ∑ i, u i = (n : ℝ) := by
      have hc : (Fintype.card P.V : ℝ) ≠ 0 := by positivity
      simp only [u,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hc]
    have hm := (weights P hn _).mpr ⟨u,fun i => (hu i).le,hs,rfl⟩
    obtain ⟨t,ht,he⟩ := beyond hx hm
    obtain ⟨v,hv,hv',hf⟩ := (weights P hn _).mp he
    have h : 0 < t := zero_lt_one.trans ht
    have ha : 0 < 1-t⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ ht)
    obtain ⟨hk,hl⟩ := interpolate P hs hv' t⁻¹
    rw [hf,lineMap_lineMap_right,inv_mul_cancel₀ h.ne',lineMap_apply_one] at hl
    exact ⟨_,fun i => add_pos_of_pos_of_nonneg (mul_pos ha (hu i))
      (mul_nonneg (inv_nonneg.mpr h.le) (hv i)),hk,hl⟩
  rintro ⟨v,hv,hv',rfl⟩
  have hx := (weights P hn _).mpr ⟨v,fun i => (hv i).le,hv',rfl⟩
  obtain ⟨y,hy⟩ := Set.Nonempty.intrinsicInterior (convex P n) ⟨_,hx⟩
  obtain ⟨u,-,hu,rfl⟩ := (weights P hn _).mp (intrinsicInterior_subset hy)
  have hf : ∀ᶠ t in 𝓝 (1 : ℝ), ∀ i, 0 < (1-t)*u i+t*v i := by
    apply Filter.eventually_all.mpr
    intro i
    have hc : Continuous (fun t : ℝ => (1-t)*u i+t*v i) := by fun_prop
    exact (hc.tendsto 1).eventually (eventually_gt_nhds (by simpa using hv i))
  have hg : ∀ᶠ t in 𝓝[>] (1 : ℝ), 1 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,ht'⟩ := (hg.and (hf.filter_mono nhdsWithin_le_nhds)).exists
  have h : 0 < t := zero_lt_one.trans ht
  obtain ⟨hk,hl⟩ := interpolate P hu hv' t
  have hz := (weights P hn _).mpr ⟨_,fun i => (ht' i).le,hk,hl⟩
  have hlt : 0 < 1-t⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ ht)
  have hle : 1-t⁻¹ ≤ 1 := sub_le_self _ (inv_nonneg.mpr h.le)
  have hi := towards (convex P n) hy hz hlt hle
  rw [lineMap_apply_one_sub,lineMap_lineMap_right,inv_mul_cancel₀ h.ne',lineMap_apply_one] at hi
  exact hi

end Relative

/-- On every positive dilate, strict barycentric weights describe the actual
interior relative to the affine span of that dilate. -/
theorem center_iff_relative (P : Body) [Nonempty P.V] (n : ℕ) (hn : 0 < n) (x : Pt P) :
    Center P n x ↔ (fun j => (x j : ℝ)) ∈ intrinsicInterior ℝ
      ((fun y => (n : ℝ) • y) '' convexHull ℝ (Set.range (node P))) := by
  rw [←Relative.hull,Relative.positive_weights P hn]
  constructor
  · rintro ⟨w,hw,hs,he⟩
    refine ⟨w,hw,hs,?_⟩
    funext j
    simpa only [sum_apply,Pi.smul_apply,smul_eq_mul] using (he j).symm
  rintro ⟨w,hw,hs,he⟩
  refine ⟨w,hw,hs,?_⟩
  intro j
  simpa only [sum_apply,Pi.smul_apply,smul_eq_mul] using (congrFun he j).symm

end Persist.Growth
