import Sign

noncomputable section
open GeoJoin Persist Persist.Horizon Persist.Horizon.Reader
open Persist.CentralJoin Reeve Polynomial
open scoped Classical
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 240000

namespace RefereeAudit

/-- A polynomial identity for the normalized function F=(1-t)E.
    This definition avoids evaluating F at poles or choosing a reduced fraction. -/
def Mirror (F : GradedSeries) (d : ℕ) : Prop :=
  ∃ A B : BiPoly, B.coeff 0 = 1 ∧ (B : GradedSeries) * F = (A : GradedSeries) ∧
    ∀ t q : ℂ, t ≠ 0 → q ≠ 0 →
       q^d * ev t q A * ev t⁻¹ q⁻¹ B =
         (-1:ℂ)^d * ev t⁻¹ q⁻¹ A * ev t q B

variable {F G H : GradedSeries} {d e : ℕ}

theorem Mirror.mul (f : Mirror F d) (g : Mirror G e) : Mirror (F*G) (d+e) := by
  obtain ⟨A,B,hb,he,h⟩ := f
  obtain ⟨M,N,hn,hk,k⟩ := g
  refine ⟨A*M,B*N,?_,?_,?_⟩
  · rw [mul_coeff_zero,hb,hn,one_mul]
  · rw [coe_mul,coe_mul,mul_mul_mul_comm (B:GradedSeries) (N:GradedSeries) F G,he,hk]
  intro t q ht hq
  simp only [map_mul,pow_add]
  calc
    _ = (q^d * ev t q A * ev t⁻¹ q⁻¹ B) * (q^e * ev t q M * ev t⁻¹ q⁻¹ N) := by ring
    _ = _ := by rw [h t q ht hq,k t q ht hq];ring

theorem Mirror.extra (f : Mirror F d)
    (e : (bn 1 2 : GradedSeries)*H = (Persist.plus 1 1 : GradedSeries)*F) :
    Mirror H (d+1) := by
  obtain ⟨A,B,hb,he,h⟩ := f
  refine ⟨A*Persist.plus 1 1,B*bn 1 2,?_,?_,?_⟩
  · rw [mul_coeff_zero,hb,bn_zero 1 2 (by decide),one_mul]
  · rw [coe_mul,coe_mul,mul_assoc,e,mul_left_comm,he,mul_comm]
  intro t q ht hq
  have hs : q * ev t q (Persist.plus 1 1) * ev t⁻¹ q⁻¹ (bn 1 2) =
      (-1:ℂ) * ev t⁻¹ q⁻¹ (Persist.plus 1 1) * ev t q (bn 1 2) := by
    simp only [ev_plus,ev_bn,pow_one]
    field_simp
    ring
  simp only [map_mul,pow_succ]
  calc
    _ = (q^d * ev t q A * ev t⁻¹ q⁻¹ B) *
       (q * ev t q (Persist.plus 1 1) * ev t⁻¹ q⁻¹ (bn 1 2)) := by ring
    _ = _ := by rw [h t q ht hq,hs];ring

theorem mirror_point : Mirror (Reader.norm GeoJoin.pure) 0 := by
  obtain ⟨E,hE,hc⟩ := pure_formula
  rw [mul_one,hE.unique (actual_grades _)] at hc
  refine ⟨1,1,by simp,?_,?_⟩
  · rw [coe_one,one_mul,Reader.norm,hc,coe_one]
  intro t q _ _
  simp

theorem mirror_reciprocity {P : Body} (p : Quant P) (f : Mirror (Reader.norm P) (dim P)) :
    Reciprocal P := by
  obtain ⟨A,B,hb,he,h⟩ := f
  have hd : (B * bn 1 0).coeff 0 = 1 := by
    rw [mul_coeff_zero,hb,bn_zero 1 0 (by decide),one_mul]
  have hc : ((B * bn 1 0 : BiPoly):GradedSeries)* grades P = (A : GradedSeries) := by
    rw [coe_mul,mul_assoc]
    exact he
  have ho : ((B * bn 1 0 : BiPoly):GradedSeries)* Growth.series true P =
      ((X*A : BiPoly):GradedSeries) := by
    rw [p.open_series,mul_left_comm,hc,coe_mul,coe_X]
  refine ⟨_,Growth.actual_open p.simple,Growth.values_of_cross hd hd hc ho ?_⟩
  intro t q ht hq _ _
  have e : t * (1-t⁻¹) = -(1-t) := by rw [mul_sub,mul_one,mul_inv_cancel₀ ht];ring
  simp only [map_mul,ev_X,ev_bn,pow_zero,mul_one,pow_one,pow_succ (-1:ℂ) (dim P)]
  calc
    _ = (q^dim P * ev t q A * ev t⁻¹ q⁻¹ B) * (t * (1-t⁻¹)) := by ring
    _ = _ := by rw [h t q ht hq,e];ring

end RefereeAudit
