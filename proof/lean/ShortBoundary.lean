import WgFinal

/-! One fewer dilation in the scalar reader. The additional boundary
condition is the specialization of (1-t)E at t=1 in the grading variable.
The result applies to the internal family defined in WgFamily. -/
noncomputable section
namespace Persist.Horizon.Audit
open GeoJoin Finset Reeve Polynomial Growth CentralJoin Reader
open scoped Classical
set_option maxHeartbeats 2000000

lemma flip_eval (p : BiPoly) (x : ℤ) :
    ((Growth.flip p).map atOne).eval x = (p.map (evalRingHom x)).eval 1 := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [map_add, Polynomial.map_add,eval_add,hp,hr]
  | monomial i f =>
    induction f using Polynomial.induction_on' with
    | add p r hp hr =>
      rw [map_add,map_add,Polynomial.map_add,Polynomial.map_add,eval_add,eval_add,hp,hr]
    | monomial j r =>
      change ((Bivariate.swap (monomial i (monomial j r))).map atOne).eval x = _
      rw [Bivariate.swap_monomial_monomial]
      simp [atOne,eval_monomial]

theorem boundary {P : Body} [Nonempty P.V] {A B : BiPoly} (x : ℤ)
    (h : Clearing (Reader.norm P) A B) :
    (B.map (evalRingHom x)).eval 1 =
    (A.map (evalRingHom x)).eval 1 * (1-x)^dim P := by
  have hc : Clearing (Growth.delta (grades P)) A B := by rw [delta_eq]; exact h
  have hr : SceneSeries false P (grades P) := by rw [←Growth.closed]; exact Growth.model _ _
  have e := Sign.specialize_clear hr (hr.reflects.clearing hc).eq
  rw [←flip_eval,←flip_eval,e,eval_mul,eval_pow,eval_sub,eval_one,eval_X]

end Persist.Horizon.Audit
