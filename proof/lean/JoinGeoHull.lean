import JoinGeoVertex

/-! The homogeneous description really tests lattice points in the dilated convex hull. -/
noncomputable section
namespace GeoJoin
open Finset
open scoped Classical
set_option maxHeartbeats 2300000
variable {P : Body}

theorem hull_weights (P : Body) (z : P.A → ℝ) :
    z ∈ convexHull ℝ (Set.range (node P)) ↔
    ∃ c : P.V → ℝ, (∀ i, 0 ≤ c i) ∧ (∑ i, c i) = 1 ∧ ∑ i, c i • node P i = z := by
  constructor
  · intro hz
    let S := {a : P.A → ℝ | ∃ c : P.V → ℝ, (∀ i, 0 ≤ c i) ∧ (∑ i,c i) = 1 ∧
      ∑ i,c i • node P i = a}
    have hS : Set.range (node P) ⊆ S := by
      rintro _ ⟨i,rfl⟩
      exact ⟨fun j => if j=i then 1 else 0, by intro j;dsimp;split <;> norm_num,
        by simp,by simp [ite_smul]⟩
    have hc : Convex ℝ S := by
      rintro _ ⟨u,hu,hs,rfl⟩ _ ⟨v,hv,ht,rfl⟩ a b ha hb h
      refine ⟨fun i => a*u i+b*v i,
        fun i => add_nonneg (mul_nonneg ha (hu i)) (mul_nonneg hb (hv i)),?_,?_⟩
      · rw [sum_add_distrib,←mul_sum,←mul_sum,hs,ht,mul_one,mul_one,h]
      · simp only [add_smul,mul_smul,sum_add_distrib,smul_sum]
    exact convexHull_min hS hc hz
  · rintro ⟨u,hu,hs,he⟩
    exact mem_convexHull_of_exists_fintype u (node P) hu hs (fun i => ⟨i,rfl⟩) he

end GeoJoin
