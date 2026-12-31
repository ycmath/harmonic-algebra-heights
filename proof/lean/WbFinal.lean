import WbDegree
import WbForce

/-! Coefficient support and specialization at one for the requested
jet. The degree argument in fact also handles both zero boundaries. -/
noncomputable section
namespace Persist.Horizon.Book
set_option maxHeartbeats 2000000

theorem target_bounds {n m i : ℕ} {p : PS} (hm : 0 < m)
    (hp : Conforming n p) (hd : Covered n m p) (hi : 1 ≤ i) (hin : i ≤ n) :
    (cf i (jet (targetSeries m p))).eval 1=0 ∧
    (∀ j, j < m → (cf i (jet (targetSeries m p))).coeff j = 0) ∧
    (∀ j, i*m < j → (cf i (jet (targetSeries m p))).coeff j = 0) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  have hw := RelativeSupport.target_jet hp hd hin
  refine ⟨hw.mass,?_,fun j hj => Polynomial.coeff_eq_zero_of_natDegree_lt (hw.upper.trans_lt hj)⟩
  intro j hj
  obtain ⟨f,hf⟩ := hw.lower
  rw [hf,q,Polynomial.coeff_X_pow_mul',if_neg (not_le.mpr hj)]

end Persist.Horizon.Book
