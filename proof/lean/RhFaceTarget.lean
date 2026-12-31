import RhFaceCount

/- The positive-height products and the two faces. Height zero
   contributes only constants and works without an origin hypothesis. -/
noncomputable section
namespace Persist.Harmonic.Face
open GeoJoin MvPolynomial Finset
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

lemma zero_coords (P : Body) (x : Scene P 0) : coords P 0 x = 0 := by
  obtain ⟨c,hc,hs,he⟩ := x.property
  rw [Nat.cast_zero] at hs
  have h (i) : c i = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun i _ => hc i)).mp hs i (mem_univ _)
  funext k
  change (x.val k : ℝ) = 0
  rw [he]
  simp [h]

lemma height_zero {P : Body} {F : Form P} {j : ℕ} (hj : 0<j) (hf : F ∈ part P 0 j) :
    F = 0 := by
  apply MvPolynomial.ext
  intro a
  rw [coeff_zero]
  by_cases ha : a.degree = j
  · have hn : a ≠ 0 := by intro h; rw [h,map_zero] at ha;omega
    have hz : Moments.test F (monomial a 1) = 0 := by
      apply ((part_iff P 0 j F).mp hf).on_zero ((totalDegree_monomial_le ..).trans ha.le)
      intro x
      rw [zero_coords,eval_zero,constantCoeff_eq,coeff_monomial]
      split <;> first | rfl | contradiction
    rw [Moments.test_monomial] at hz
    exact (mul_eq_zero.mp hz).resolve_left (Extract.fac_ne (P:=P) a)
  exact IsHomogeneous.coeff_eq_zero hf.1 ha

end Persist.Harmonic.Face
