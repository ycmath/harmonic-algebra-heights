import ShortBoundary

noncomputable section
namespace Persist.Horizon.Audit
open GeoJoin Finset Reeve Polynomial Growth CentralJoin Reader
open scoped Classical
set_option maxHeartbeats 2000000

/-- Heights 0,...,2d-1. For a point this is empty. -/
abbrev Prefix (d : ℕ) := Fin (2*d) → ℤ
def before (P : Body) (d : ℕ) (x : ℤ) : Prefix d :=
    fun i => sample P x i.val

/-- The last zero only simplifies indexing. No fitted equation uses it. -/
def pad {d : ℕ} (v : Prefix d) : Input d :=
    fun i => if hi : i.val < 2*d then v ⟨i.val, hi⟩ else 0

structure ShortFit {d : ℕ} (x : ℤ) (v : Prefix d) (N D : ℤ[X]) : Prop where
  numerator : N.natDegree ≤ d
  denominator : D.natDegree ≤ d
  last : D.coeff d ≠ 0
  agrees : ∀ n, n < 2*d → (D*normalized (pad v)).coeff n = N.coeff n
  endpoint : D.eval 1 = N.eval 1 * (1-x)^d

variable {P : Body} {d a b : ℕ} {x : ℤ} {v : Prefix d} {N D M E : ℤ[X]}

lemma short_actual {A B : BiPoly} {w : ℕ}
    (hp : Simple P) (hd : dim P=d)
    (he : Clearing (Reader.norm P) A B) (ha : Lead A d (X^(w+a)))
    (hb : Lead B d ((-1)^d * X^(w+d))) (hx : 1<x) :
    ShortFit x (before P d x) (A.map (evalRingHom x)) (B.map (evalRingHom x)) := by
  haveI := hp.ne
  have h := fit_of_record he ha hb hx
  refine ⟨h.numerator,h.denominator,h.last,?_,by rw [←hd];exact boundary x he⟩
  intro n hn
  rw [←h.agrees n hn.le,normalized,normalized,←mul_assoc,←mul_assoc,coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro z hz
  have := mem_antidiagonal.mp hz
  have hu : z.2 < 2*d := by omega
  rw [initial_coeff _ _ _ _ hu.le]
  let k : Fin (2*d+1) := ⟨z.2,by omega⟩
  rw [initial,finset_sum_coeff,sum_eq_single_of_mem k (mem_univ _)]
  · rw [coeff_monomial,if_pos (show k.val=z.2 from rfl)]
    simp [pad,before,hu,k]
  intro i _ hi
  rw [coeff_monomial,if_neg (fun e => hi (Fin.ext e))]

lemma ShortFit.times (h : ShortFit x v N D) (Y : ℤ[X]) (j : ℕ) (hj : j<2*d) :
    (Y*(D*normalized (pad v))).coeff j=(Y*N).coeff j := by
  rw [coeff_mul,coeff_mul]
  refine sum_congr rfl fun i hi => ?_
  have := mem_antidiagonal.mp hi
  rw [h.agrees _ (by omega)]

theorem ShortFit.agreement (h : ShortFit x v N D) (g : ShortFit x v M E) :
    N*E = M*D := by
  let T := N*E-M*D
  have lo : ∀ j, j < 2*d → T.coeff j = 0 := by
    intro j hj
    rw [show T=N*E-M*D from rfl,coeff_sub,mul_comm N,mul_comm M,
      ←h.times E j hj,←g.times D j hj,mul_left_comm,sub_self]
  have hi : T.natDegree ≤ 2*d := by
    rw [two_mul]
    simpa only [max_self] using natDegree_sub_le_of_le (natDegree_mul_le.trans (Nat.add_le_add h.numerator g.denominator))
      (natDegree_mul_le.trans (Nat.add_le_add g.numerator h.denominator))
  have e : T.eval 1 = 0 := by
    rw [show T=N*E-M*D from rfl,eval_sub,eval_mul,eval_mul,h.endpoint,g.endpoint]
    ring
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hi),sum_range_succ] at e
  have z : (∑ j∈range (2*d), T.coeff j * 1^j)=0 :=
    sum_eq_zero (fun j hj => by rw [lo j (mem_range.mp hj),zero_mul])
  rw [z,zero_add,one_pow,mul_one] at e
  have : T=0 := by
    ext j
    rw [coeff_zero]
    rcases lt_trichotomy j (2*d) with hj|rfl|hj
    · exact lo j hj
    · exact e
    exact coeff_eq_zero_of_natDegree_lt (hi.trans_lt hj)
  exact sub_eq_zero.mp this

theorem ShortFit.cross (h : ShortFit x v N D) (g : ShortFit x v M E) :
    N.coeff d * E.coeff d = M.coeff d * D.coeff d := by
  rw [←coeff_mul_add_eq_of_natDegree_le h.numerator g.denominator,
      ←coeff_mul_add_eq_of_natDegree_le g.numerator h.denominator,h.agreement g]
end Persist.Horizon.Audit
