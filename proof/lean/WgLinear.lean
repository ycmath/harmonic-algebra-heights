import WgRecovery

/-! A finite certificate for recovery. Its equations only involve the
supplied vector of integers and two ordinary polynomials. The last
coefficients of any solution yield the same ratio even if the fraction
has common factors. -/
noncomputable section
namespace Persist.Horizon.Reader
open GeoJoin Finset Reeve Polynomial Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000

abbrev Input (d : ℕ) := Fin (2*d+1) → ℤ

def readings (P : Body) (d : ℕ) (x : ℤ) : Input d :=
  fun i => sample P x i.val

def initial {d : ℕ} (v : Input d) : Polynomial ℤ :=
  ∑ i, monomial i.val (v i)

def normalized {d : ℕ} (v : Input d) : Polynomial ℤ := (1-X)*initial v

structure Fit {d : ℕ} (v : Input d) (N D : Polynomial ℤ) : Prop where
  numerator : N.natDegree ≤ d
  denominator : D.natDegree ≤ d
  last : D.coeff d ≠ 0
  agrees : ∀ n, n ≤ 2*d → (D*normalized v).coeff n = N.coeff n

variable {P : Body} {d a : ℕ} {x : ℤ} {v : Input d} {N D M E : Polynomial ℤ}

lemma initial_coeff (P : Body) (d : ℕ) (x : ℤ) (n : ℕ) (hn : n ≤ 2*d) :
    (initial (readings P d x)).coeff n = sample P x n := by
  let k : Fin (2*d+1) := ⟨n,Nat.lt_succ_of_le hn⟩
  rw [initial,finset_sum_coeff,sum_eq_single_of_mem k (mem_univ k)]
  · rw [coeff_monomial,if_pos (show k.val=n from rfl)]
    rfl
  intro i _ hi
  rw [coeff_monomial,if_neg (fun e => hi (Fin.ext e))]

lemma read_product (P : Body) (d : ℕ) (x : ℤ) (A : BiPoly) (n : ℕ) (hn : n ≤ 2*d) :
    (A.map (evalRingHom x) * initial (readings P d x)).coeff n =
      evalRingHom x (PowerSeries.coeff n ((A:GradedSeries)*grades P)) := by
  rw [coeff_mul,PowerSeries.coeff_mul,map_sum]
  refine sum_congr rfl fun i hi => ?_
  have := mem_antidiagonal.mp hi
  rw [map_mul,coeff_map,coeff_coe,initial_coeff P d x _ (by omega)]
  rfl

lemma map_corrector (x : ℤ) : (bn 1 0).map (evalRingHom x) = 1-X := by
  simp [bn]

lemma fit_of_record {A B : BiPoly} {w : ℕ}
    (he : Clearing (norm P) A B) (ha : Lead A d (X^(w+a)))
    (hb : Lead B d ((-1)^d * X^(w+d))) (hx : 1<x) :
    Fit (readings P d x) (A.map (evalRingHom x)) (B.map (evalRingHom x)) := by
  refine ⟨natDegree_map_le.trans ha.bound, natDegree_map_le.trans hb.bound,?_,?_⟩
  · rw [coeff_map,hb.coeff]
    simp only [coe_evalRingHom,eval_mul,eval_pow,eval_X,eval_neg,eval_one]
    exact mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by omega))
  intro n hn
  rw [normalized,←map_corrector x,←mul_assoc,←Polynomial.map_mul,
    read_product _ _ _ _ _ hn,Polynomial.coe_mul,mul_assoc]
  change evalRingHom x (PowerSeries.coeff n ((B:GradedSeries) * norm P)) = _
  rw [he.eq,coeff_coe,coeff_map]

lemma Fit.times (h : Fit v N D) (Y : Polynomial ℤ) :
    (Y * (D*normalized v)).coeff (d+d) = (Y*N).coeff (d+d) := by
  rw [coeff_mul,coeff_mul]
  refine sum_congr rfl fun i hi => ?_
  have := mem_antidiagonal.mp hi
  rw [h.agrees _ (by omega)]

theorem Fit.cross (h : Fit v N D) (g : Fit v M E) :
    N.coeff d * E.coeff d = M.coeff d * D.coeff d := by
  rw [←coeff_mul_add_eq_of_natDegree_le h.numerator g.denominator,
      ←coeff_mul_add_eq_of_natDegree_le g.numerator h.denominator,mul_comm N,mul_comm M,
      ←h.times,←g.times,mul_left_comm E D]

end Persist.Horizon.Reader
