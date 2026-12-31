import WfRecord

/-! The point gives the zero-dimensional initial case. A two-level
construction contributes the same extra factor as the interval. -/
noncomputable section
namespace Persist.Horizon.Reader
open GeoJoin Reeve Polynomial Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 220000

theorem point : Expansion GeoJoin.pure 0 0 := by
  obtain ⟨E,he,hc⟩ := pure_formula
  rw [mul_one,he.unique (actual_grades _)] at hc
  refine ⟨0,1,1,⟨one_ne_zero,?_⟩,?_,?_⟩
  · rw [Polynomial.coe_one,one_mul,norm,hc,Polynomial.coe_one]
  · simpa using lead_one
  simpa using lead_one

lemma lead_plus : Lead (Persist.plus 1 1) 1 X := by
  constructor
  · rw [Persist.plus,pow_one,pow_one]
    exact natDegree_add_le _ _ |>.trans (by simp)
  rw [Persist.plus,coeff_add,coeff_C_mul_X_pow,if_pos rfl]
  simp [Polynomial.coeff_one]

variable {P Q : Body} {d e a b : ℕ}

lemma norm_D (hp : Quant P) (hq : Quant Q) :
    (bn 1 2 : GradedSeries) * norm (D P Q) =
      (Persist.plus 1 1 : GradedSeries) * (norm P * norm Q) := by
  unfold norm
  rw [mul_left_comm _ _ (grades _),D_grades hp hq]
  ring

theorem Expansion.double (p : Expansion P d a) (q : Expansion Q e b)
    (hp : Quant P) (hq : Quant Q) :
    Expansion (D P Q) (d+e+1) (a+b) := by
  obtain ⟨w,N1,D1,h1,hN1,hD1⟩ := p
  obtain ⟨u,N2,D2,h2,hN2,hD2⟩ := q
  refine ⟨w+u+1,N1*N2*Persist.plus 1 1,D1*D2*bn 1 2,
    ⟨mul_ne_zero (mul_ne_zero h1.nz h2.nz) (Corner.factor_ne _),?_⟩,?_,?_⟩
  · rw [coe_mul,coe_mul,coe_mul,coe_mul,mul_assoc,norm_D hp hq,←h1.eq,←h2.eq]
    ring
  · rw [show w+u+1+(a+b)=w+a+(u+b)+1 by omega,pow_succ,pow_add]
    exact (hN1.mul hN2).mul lead_plus
  rw [show w+u+1+(d+e+1)=w+d+(u+e)+2 by omega,
    pow_succ (-1 : Polynomial ℤ),pow_add (-1 : Polynomial ℤ),pow_add X,pow_add X]
  convert (hD1.mul hD2).mul (lead_bn 2) using 1
  ring

end Persist.Horizon.Reader
