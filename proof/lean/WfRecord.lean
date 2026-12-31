import WfLeading

/-! A clearing of (1-t)E with height degree d in numerator and
denominator. The difference of the two last exponents records the
obstruction after adding d. Each input may have its own capacity. -/
noncomputable section
namespace Persist.Horizon.Reader
open GeoJoin Reeve Polynomial Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000

def norm (P : Body) : GradedSeries := (bn 1 0 : GradedSeries)*grades P

def Expansion (P : Body) (d a : ℕ) : Prop :=
  ∃ (w : ℕ) (N D : BiPoly), Clearing (norm P) N D ∧
    Lead N d (X^(w+a)) ∧ Lead D d ((-1)^d * X^(w+d))

variable {P Q : Body} {d e a b : ℕ}

theorem norm_vertex (v : P.V) (hq : Quant Q) :
    norm (Vertex.S P Q v) = norm P * norm Q := by
  unfold norm
  rw [Vertex.closed_eq v hq]
  ring

theorem Expansion.insert (p : Expansion P d a) (q : Expansion Q e b)
    (v : P.V) (hq : Quant Q) :
    Expansion (Vertex.S P Q v) (d+e) (a+b) := by
  obtain ⟨w,N,D,hp,hN,hD⟩ := p
  obtain ⟨u,M,E,hr,hM,hE⟩ := q
  refine ⟨w+u,N*M,D*E,⟨mul_ne_zero hp.nz hr.nz,?_⟩,?_,?_⟩
  · rw [norm_vertex v hq,coe_mul,coe_mul,mul_mul_mul_comm,hp.eq,hr.eq]
  · rw [show w+u+(a+b)=w+a+(u+b) by omega,pow_add]
    exact hN.mul hM
  rw [show w+u+(d+e)=w+d+(u+e) by omega,pow_add,pow_add,mul_mul_mul_comm]
  exact hD.mul hE

end Persist.Horizon.Reader
