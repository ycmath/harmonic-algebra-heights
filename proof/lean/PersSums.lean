import PersRanks
import PersRows

/-! Bounds are taken on actual points, without hypotheses on the series of the partner. -/
noncomputable section
namespace Persist
open GeoJoin Reeve Finset Polynomial
open scoped Classical
set_option maxHeartbeats 1600000

variable {P : Body} {E : GradedSeries}

theorem Models.row_fin (ha : Models P E) (n : ℕ) :
    ∃ d, (∑ i ∈ range (d+1), realGrade P n i) = Nat.card (Scene P n) ∧
    PowerSeries.coeff n E = ∑ i ∈ range (d+1), C (realGrade P n i : ℤ) * X^i := by
  obtain ⟨d,hc,hz⟩ := finite_grade P n
  refine ⟨d,hc,?_⟩
  ext L
  rw [ha n L, Polynomial.finset_sum_coeff]
  by_cases h : L ≤ d
  · simp [h]
  · simp [h,hz L (by omega)]

theorem zero_scene (P : Body) (x : Scene P 0) : x.val = 0 := by
  funext j
  have h := scene_bound P 0 x j
  simpa using h

theorem Models.at_zero (ha : Models P E) : PowerSeries.coeff 0 E = 1 := by
  haveI : Unique (Scene P 0) := ⟨⟨⟨0,inside_zero P⟩⟩,fun x => Subtype.ext (zero_scene P x)⟩
  have top (d : ℕ) : degreeFiltration P 0 d = ⊤ := by
    apply top_unique
    intro f _
    exact ⟨MvPolynomial.C (f default),by simp,fun i => by rw [MvPolynomial.eval_C,Subsingleton.elim i default]⟩
  have rk (d : ℕ) : GeoJoin.h P 0 d = 1 := by
    rw [GeoJoin.h,top d,finrank_top,Module.finrank_pi,Fintype.card_unique]
  ext L
  rw [ha,grade_eq,GeoJoin.ehr,rk,rk]
  cases L <;> simp [Polynomial.coeff_one]

end Persist
