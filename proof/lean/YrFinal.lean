import YrGrades

/-! The two recursive evaluations are exact degree enumerators.
Each index occurs once. Distinct indices may carry identical shapes. -/
noncomputable section
namespace Persist.Twelve.Read
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000

variable {σ : Type} [Fintype σ]

theorem initial_eq (c : σ → Shape) (h : ∀ i, OK (c i)) (s : Bool)
    (E : List σ) (h₁ : E.Nodup) (h₂ : ∀ i,i∈E) :
    initial s (E.map c) = ∑ j ∈ range 13, Nat.card (topSet c s j) * radix^j := by
  rw [initial,front_sum c h s E h₁ 12 (by decide)]
  simp_rw [lead_grades c h s]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  refine weighted_count (cloud E) (fun v => size v ≤ j ∧
    Twelve.take s (j-size v) + pay c v ≤ 12) ?_ _
  intro v hv
  exact fits_cloud E h₂ v (by have := mem_range.mp hj; omega)

theorem periodic_eq (c : σ → Shape) (h : ∀ i, OK (c i))
    (E : List σ) (h₁ : E.Nodup) (h₂ : ∀ i,i∈E) :
    periodic (E.map c) = ∑ d ∈ range 18, Nat.card (tailSet c d) * radix^d := by
  rw [periodic,later_sum c h E h₁ 17 1 (by decide)]
  simp_rw [rest_grades c h]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  refine weighted_count (cloud E) (fun v => ¬hit c v ∧ pay c v = d+size v) ?_ _
  intro v hv
  exact fits_cloud E h₂ v ((size_le_pay c h v).trans (Pack.bound c h v hv.1))

end Persist.Twelve.Read
