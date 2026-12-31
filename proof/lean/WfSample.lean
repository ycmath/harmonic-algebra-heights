import WfRecord

/-! The coefficient of height 2d in a cross product only uses heights
0 through 2d of the two observed series. A single grade evaluation
at any integer greater than one separates the resulting powers. -/
noncomputable section
namespace Persist.Horizon.Reader
open GeoJoin Reeve Polynomial Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000

def sample (P : Body) (x : ℤ) (n : ℕ) : ℤ :=
  (PowerSeries.coeff n (grades P)).eval x

variable {P Q : Body} {d a b : ℕ} {x : ℤ}

lemma sample_mult (B : GradedSeries) (k : ℕ)
    (h : ∀ i, i ≤ k → sample P x i = sample Q x i) :
    (PowerSeries.coeff k (B * grades P)).eval x =
      (PowerSeries.coeff k (B * grades Q)).eval x := by
  change evalRingHom x _ = evalRingHom x _
  rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_antidiagonal.mp hi
  rw [map_mul,map_mul]
  exact congrArg (_ * ·) (h i.2 (by omega))

lemma cross_sample {N D M E : BiPoly} (hp : Clearing (norm P) N D)
    (hq : Clearing (norm Q) M E)
    (h : ∀ i, i ≤ 2*d → sample P x i = sample Q x i) :
    ((N*E).coeff (d+d)).eval x = ((M*D).coeff (d+d)).eval x := by
  let B : GradedSeries := D * (E : GradedSeries) * (bn 1 0 : GradedSeries)
  have l : B * grades P = ((N*E : BiPoly) : GradedSeries) := by
    rw [coe_mul,←hp.eq,norm]
    unfold B
    ring
  have r : B * grades Q = ((M*D : BiPoly) : GradedSeries) := by
    rw [coe_mul,←hq.eq,norm]
    unfold B
    ring
  rw [two_mul] at h
  have he := sample_mult B (d+d) h
  rwa [l,r,coeff_coe,coeff_coe] at he

theorem Expansion.recover (p : Expansion P d a) (q : Expansion Q d b)
    (hx : 1 < x) (h : ∀ i, i ≤ 2*d → sample P x i = sample Q x i) : a=b := by
  obtain ⟨w,N,D,hp,hN,hD⟩ := p
  obtain ⟨u,M,E,hq,hM,hE⟩ := q
  have he := cross_sample hp hq h
  rw [(hN.mul hE).coeff,(hM.mul hD).coeff] at he
  simp only [eval_mul,eval_pow,eval_X,eval_neg,eval_one] at he
  rw [mul_left_comm _ ((-1:ℤ)^d),mul_left_comm _ ((-1:ℤ)^d) (_ ^ (w+d)),
    ←pow_add,←pow_add] at he
  have hu := mul_left_cancel₀ (pow_ne_zero d (by decide : (-1:ℤ)≠0)) he
  have := (pow_right_strictMono₀ hx).injective hu
  omega

end Persist.Horizon.Reader
