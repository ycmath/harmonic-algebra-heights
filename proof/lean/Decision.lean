import Box
import NegativeHeight

noncomputable section
open GeoJoin Persist Persist.Horizon Persist.Horizon.Reader Persist.Horizon.Corner
open Persist.CentralJoin Persist.Harmonic Reeve Polynomial Finset
open scoped Classical
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000

namespace RefereeAudit
section seeds
variable [sc : Scale]

lemma den_start (u : Data) : (denominator u false).coeff 0 = 1 := by
  rw [Reader.denominator,mul_coeff_zero,bn_zero 1 _ (by decide),one_mul]
  change Polynomial.constantCoeff (∏ i, bn 1 (radix u false i)) = 1
  rw [map_prod]
  exact prod_eq_one (fun _ _ => bn_zero 1 _ (by decide))

lemma reverse_denominator (u : Data) {t q : ℂ} (ht : t≠0) (hq : q≠0) :
    t^(Fintype.card (Reg u)+1) * q^(offset u false + (Fintype.card (Reg u)+1)) *
      ev t⁻¹ q⁻¹ (denominator u false) =
    (-1:ℂ)^(Fintype.card (Reg u)+1) * ev t q (denominator u false) := by
  have hs := prod_congr (s₁:=univ) rfl
    (fun i : Reg u => fun _ => Layers.Reflection.one_factor 1 (radix u false i) ht hq)
  simp only [pow_one,prod_mul_distrib,prod_const,card_univ,prod_pow_eq_pow_sum] at hs
  have hh := Layers.Reflection.one_factor 1 (horizontal u false) ht hq
  rw [pow_one] at hh
  have e : offset u false + (Fintype.card (Reg u)+1) =
      horizontal u false + ∑ i,radix u false i := by
    rw [offset,sum_radix]
    have := hor_pos u false
    omega
  rw [Reader.denominator,map_mul,map_mul (ev t q),map_prod,map_prod,e,pow_add q,pow_succ t,
      pow_succ (-1:ℂ)]
  calc
    _ = (t * q^(horizontal u false) * ev t⁻¹ q⁻¹ (bn 1 (horizontal u false))) *
      (t^(Fintype.card (Reg u)) * q^(∑ i,radix u false i) *
        ∏ i, ev t⁻¹ q⁻¹ (bn 1 (radix u false i))) := by ring
    _ = _ := by rw [hh,hs];ring

theorem mirror_R (u : Data) :
    Mirror (Reader.norm (body u false)) (dim (body u false)) := by
  have e : dim (body u false) = Fintype.card (Reg u)+1 := by
    rw [Geometry.dimension,reg_count];omega
  rw [e]
  refine ⟨numerator u false,denominator u false,den_start u,(body_clearing u false).eq,?_⟩
  intro t q ht hq
  rw [←reverse_numerator u ht hq]
  calc
    _ = ev t⁻¹ q⁻¹ (numerator u false) *
      (t^(Fintype.card (Reg u)+1) * q^(offset u false + (Fintype.card (Reg u)+1)) *
        ev t⁻¹ q⁻¹ (denominator u false)) := by rw [pow_add q];ring
    _ = _ := by rw [reverse_denominator u ht hq];ring

end seeds

lemma mirror_if_zero {P : Body} (p : Family P) (z : Growth.Exhibits P 0 0) :
    Mirror (Reader.norm P) (dim P) := by
  induction p with
  | point =>
    rw [Certified.point.real.2.2.1]
    exact mirror_point
  | seed t s =>
    cases s with
    | false => exact mirror_R t
    | true =>
      have e : 1 = (0:ℕ) :=
        ((Certified.seed t true).real.2.2.2.2.2.2.2.unique z).1
      omega
  | insert v p q ihp ihq =>
    obtain ⟨a,ha⟩ := p.certified
    obtain ⟨b,hb⟩ := q.certified
    have e : a+b=0 := ((ha.insert hb v).real.2.2.2.2.2.2.2.unique z).1
    obtain rfl : a=0 := by omega
    obtain rfl : b=0 := by omega
    have hq := Joint.Trade.Threshold.from_realizes hb.real
    rw [Vertex.dim_S v ha.real.1 hq,norm_vertex v hq]
    exact (ihp ha.real.2.2.2.2.2.2.2).mul (ihq hb.real.2.2.2.2.2.2.2)
  | double p q ihp ihq =>
    obtain ⟨a,ha⟩ := p.certified
    obtain ⟨b,hb⟩ := q.certified
    have e : a+b=0 := ((ha.double hb).real.2.2.2.2.2.2.2.unique z).1
    obtain rfl : a=0 := by omega
    obtain rfl : b=0 := by omega
    rw [dim_D ha.real.1 hb.real.1]
    exact ((ihp ha.real.2.2.2.2.2.2.2).mul (ihq hb.real.2.2.2.2.2.2.2)).extra
      (norm_D (Joint.Trade.Threshold.from_realizes ha.real)
        (Joint.Trade.Threshold.from_realizes hb.real))

open Persist.Horizon.Audit

lemma pole_ends (l : List ℕ) :
    (denomList l).coeff 0 = 1 ∧
    Lead (denomList l) l.length ((-1)^l.length * X^l.sum) := by
  induction l with
  | nil => simp [lead_one]
  | cons i l h =>
    rw [denomList_cons,mul_coeff_zero,bn_zero 1 _ (by decide),h.1,one_mul]
    refine ⟨rfl,?_⟩
    rw [List.length_cons,List.sum_cons,add_comm l.length 1,pow_add,pow_add,pow_one]
    convert (lead_bn i).mul h.2 using 1
    ring

/-- Compare the reversed leading height coefficient with the constant row.
    This uses only the prescribed pole list and the actual open-series shift. -/
lemma zero_from_ends {P : Body} {a : ℕ} (p : Family P)
    (h : Reader.Certified P (dim P) a) (r : Reciprocal P) : a=0 := by
  obtain ⟨l,N,hl,_,hn,hc⟩ := family_poles p
  let D := denomList l
  obtain ⟨h0,hd⟩ := pole_ends l
  rw [hl] at hd
  have he := Cycle.end_value h hc hn hd.bound
  have hd' : D.coeff (dim P) ≠ 0 := by
    rw [hd.coeff]
    exact mul_ne_zero (pow_ne_zero _ (by simp)) (pow_ne_zero _ X_ne_zero)
  have hn' : N.coeff (dim P) ≠ 0 := left_ne_zero_of_mul
    (show N.coeff (dim P) * ((-1)^dim P*X^dim P) ≠ 0 by
      rw [he]
      exact mul_ne_zero hd' (pow_ne_zero _ X_ne_zero))
  have dD : D.natDegree = dim P := hd.bound.antisymm (le_natDegree_of_ne_zero hd')
  have dN := hn.antisymm (le_natDegree_of_ne_zero hn')
  let E := D * bn 1 0
  have hE : E.coeff 0 = 1 := by rw [mul_coeff_zero,h0,bn_zero 1 0 (by decide),one_mul]
  have eq : (E : GradedSeries) * grades P = (N : GradedSeries) := by
    unfold E
    rw [Polynomial.coe_mul,mul_assoc]
    exact hc.eq
  have hN : N.coeff 0 = 1 := by
    have g := congrArg PowerSeries.constantCoeff eq
    rw [map_mul,Book.grades_unit,mul_one,←PowerSeries.coeff_zero_eq_constantCoeff,
      coeff_coe,coeff_coe,hE] at g
    exact g.symm
  obtain ⟨I,hi,hr⟩ := r
  have ho : (E : GradedSeries) * I = ((X*N:BiPoly) : GradedSeries) := by
    rw [(Growth.scene_of_open h.real.1 hi).unique (Growth.model _ _),
       (Joint.Trade.Threshold.from_realizes h.real).open_series,mul_left_comm,eq,Polynomial.coe_mul,coe_X]
  let U := C ((2:ℂ)^dim P) * N.map (qe 2) * D.reverse.map (qe (2:ℂ)⁻¹)
  let V := C ((-1:ℂ)^dim P) * N.reverse.map (qe (2:ℂ)⁻¹) * D.map (qe 2)
  have hu : U = V := by
    apply mul_left_cancel₀ (show (X*(X-1):ℂ[X]) ≠ 0 from
      mul_ne_zero X_ne_zero (by simpa using X_sub_C_ne_zero (1:ℂ)))
    apply Polynomial.funext
    intro x
    rw [eval_mul,eval_mul (q:=V),eval_mul,eval_X,eval_sub,eval_X,eval_one]
    by_cases hx : x=0
    · simp [hx]
    have k := Growth.extend_cross (A:=E) (B:=X*N) (G:=E) (H:=N)
      (d:=dim P) (q:=2) hE hE (by
        intro u hu ha hb
        have g := hr _ _ _ _ hu (by norm_num : (2:ℂ) ≠ 0)
          (Value.of_clear ho ha) (Value.of_clear eq hb)
        rw [←mul_div_assoc,←mul_div_assoc] at g
        exact (div_eq_div_iff ha hb).mp g) hx
    simp only [E,map_mul,ev_X,ev_bn,pow_zero,mul_one,pow_one,pow_succ (-1:ℂ) (dim P)] at k
    have hsub : x*(1-x⁻¹) = x-1 := by rw [mul_sub,mul_one,mul_inv_cancel₀ hx]
    have hk : (x-1) * (2^dim P * ev x 2 N * ev x⁻¹ (2:ℂ)⁻¹ D) =
        (x-1) * ((-1)^dim P * ev x⁻¹ (2:ℂ)⁻¹ N * ev x 2 D) := by
      linear_combination k - (2^dim P * ev x 2 N * ev x⁻¹ (2:ℂ)⁻¹ D) * hsub
    simp only [U,V,eval_mul,eval_C,Exchange.flipped _ _ _ hx,dD,dN]
    rw [eval_map,eval_map]
    change x*(x-1)*(2^dim P * ev x 2 N * (ev x⁻¹ (2:ℂ)⁻¹ D*x^dim P)) =
      x*(x-1)*((-1)^dim P * (ev x⁻¹ (2:ℂ)⁻¹ N*x^dim P) * ev x 2 D)
    linear_combination x*x^dim P*hk
  have d0 : D.coeff 0 = 1 := h0
  have htop := congrArg (fun f : ℂ[X] => f.coeff 0) hu
  simp only [U,V,mul_coeff_zero,coeff_C_zero,coeff_map,coeff_reverse,
    revAt_zero,dN,dD,d0,hN,map_one,mul_one] at htop
  have he' := congrArg (qe (2:ℂ)⁻¹) he
  simp only [map_mul,map_pow,map_neg,map_one,qe_X,inv_pow] at he'
  have nz : qe (2:ℂ)⁻¹ (D.coeff (dim P)) ≠ 0 := by
    rw [hd.coeff,map_mul,map_pow,map_neg,map_one,map_pow,qe_X]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
  have hp : ((2:ℂ)^a)⁻¹=1 := by
    apply mul_left_cancel₀ nz
    rw [←he',mul_one,←mul_assoc,mul_comm (qe _ _),←htop,mul_right_comm,
        mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)),one_mul]
  have hp' : (2:ℕ)^a=1 := by exact_mod_cast (inv_eq_one.mp hp)
  exact (Nat.pow_eq_one.mp hp').resolve_left (by decide)

/-- The exact boundary of nonidentifiability in the printed class.
    The truth of reciprocity is determined already by a single generator
    row. It is only the positive magnitude that the prescription can hide. -/
theorem decision (P : Body) (p : PrintedFamily P) (n : ℕ) (hn : 2 ≤ n) :
    ∃ a : ℕ, PaperBody P (dim P) a ∧
      (Reciprocal P ↔ a = 0) ∧
      (Reciprocal P ↔ ∀ j : ℕ, genCount P n j = 0) := by
  have f := (same_family P).mp p
  obtain ⟨a,h⟩ := f.certified
  haveI : Nonempty P.V := h.real.1.ne
  have e : Growth.Exhibits P a a := h.real.2.2.2.2.2.2.2
  have hr : Reciprocal P ↔ a = 0 := by
    constructor
    · intro r
      exact zero_from_ends f h r
    intro hz
    subst a
    exact mirror_reciprocity (Joint.Trade.Threshold.from_realizes h.real) (mirror_if_zero f e)
  refine ⟨a,unpack f h.real,hr,?_⟩
  rw [hr]
  have he := (row_detects_positive p e n hn).not
  simpa only [not_exists,not_lt,Nat.le_zero] using he

#print axioms zero_from_ends
#print axioms decision
end RefereeAudit
