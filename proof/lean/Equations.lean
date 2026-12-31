import Literal

noncomputable section
open GeoJoin Persist Persist.Horizon Persist.Horizon.Reader
open Persist.CentralJoin Persist.Harmonic Polynomial
open scoped Classical
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 260000

namespace RefereeAudit
variable {d : ℕ}

/-- Purely finite data. The zero extension is applied only outside the range. -/
def valueAt (v : Fin (2*d+1) → ℤ) (i : ℕ) :=
  if h : i < 2*d+1 then v ⟨i,h⟩ else 0

def jump (v : Fin (2*d+1) → ℤ) : ℕ → ℤ
  | 0 => valueAt v 0
  | i+1 => valueAt v (i+1) - valueAt v i

/-- A coefficient-by-coefficient integer system with no formal series,
    no body and no variable x on the right side. -/
def equations (v : Fin (2*d+1) → ℤ) (U V : Polynomial ℤ) :=
  U.natDegree ≤ d ∧ V.natDegree ≤ d ∧ V.coeff d ≠ 0 ∧
    ∀ i : Fin (2*d+1),
      ∑ k ∈ Finset.range (i.val+1), V.coeff k * jump v (i.val-k) = U.coeff i.val

lemma initial_at (v : Fin (2*d+1) → ℤ) (i : ℕ) (hi : i ≤ 2*d) :
    (initial v).coeff i = valueAt v i := by
  have h : i < 2*d+1 := by omega
  let j : Fin (2*d+1) := ⟨i,h⟩
  rw [valueAt,dif_pos h,initial,finset_sum_coeff,
      Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [coeff_monomial,if_pos (show j.val=i from rfl)]
  intro z _ hz
  rw [coeff_monomial,if_neg (fun he => hz (Fin.ext he))]

lemma jump_at (v : Fin (2*d+1) → ℤ) (i : ℕ) (hi : i ≤ 2*d) :
    (normalized v).coeff i = jump v i := by
  rw [normalized,sub_mul,one_mul,coeff_sub,initial_at v i hi]
  cases i with
  | zero => rw [coeff_X_mul_zero,sub_zero,jump]
  | succ i => rw [coeff_X_mul,initial_at v i (by omega),jump]

lemma matrix_at (v : Fin (2*d+1) → ℤ) (V : Polynomial ℤ) (i : ℕ) (hi : i ≤ 2*d) :
    (V * normalized v).coeff i =
      ∑ k ∈ Finset.range (i+1), V.coeff k * jump v (i-k) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_congr rfl fun k _ => congrArg (V.coeff k * ·) (jump_at v (i-k) (by omega))

theorem iff_fit (v : Fin (2*d+1) → ℤ) (U V : Polynomial ℤ) :
    equations v U V ↔ Fit v U V := by
  constructor
  · rintro ⟨h₁,h₂,h₃,each⟩
    refine ⟨h₁,h₂,h₃,fun n hn => ?_⟩
    rw [matrix_at v V n hn]
    exact each ⟨n,by omega⟩
  intro g
  refine ⟨g.numerator,g.denominator,g.last,fun i => ?_⟩
  have hi : i.val ≤ 2*d := Nat.le_of_lt_succ i.isLt
  rw [← matrix_at v V i.val hi,g.agrees _ hi]

/-- The same finite rule works for every x>1 and every member of the
    class with the printed restriction on unused axes. The output is
    a property of every solution, including nonprimitive ones. -/
theorem scalar (P : Body) (p : PrintedFamily P) (hd : dim P=d)
    (x : ℤ) (hx : 1<x) :
    let v : Fin (2*d+1) → ℤ := fun i => (PowerSeries.coeff i.val (grades P)).eval x
    ∃ a : ℕ, PaperBody P d a ∧ 6*a ≤ d ∧
      (∃ U V, equations v U V) ∧
      (∀ U V, equations v U V → ∀ b : ℕ,
        U.coeff d * ((-1)^d*x^d) = V.coeff d * x^b ↔ b=a) := by
  have pf := (same_family P).mp p
  obtain ⟨a,r,⟨A,B,h⟩,each,_⟩ := finite_reader pf hd hx
  refine ⟨a,unpack pf r,bound pf r,⟨A,B,(iff_fit _ A B).mpr h⟩,?_⟩
  intro U V hv b
  have he := each U V ((iff_fit _ _ _).mp hv)
  constructor
  · intro g
    exact (pow_right_strictMono₀ hx).injective (mul_left_cancel₀ hv.2.2.1 (g.symm.trans he))
  intro eq
  exact eq.symm ▸ he

/-- The advertised grade uses no hidden choice of stretch. -/
theorem exact_horizon (h : ℕ) (hh : 1 ≤ h) :
    let j := 6*(48*(h+2))^(4*h+9)
    ∃ (P Q : Body) (d a : ℕ), PaperBody P d (a+1) ∧ PaperBody Q d a ∧ 0 < a ∧
      data_equal P Q ∧
      (∀ n, n ≤ h → PowerSeries.coeff n (grades P) = PowerSeries.coeff n (grades Q)) ∧
      PowerSeries.coeff (h+1) (grades P) - PowerSeries.coeff (h+1) (grades Q) =
        X^(j+2) - X^(j+1) ∧ h+1 ≤ 2*d := by
  obtain ⟨P,Q,d,a,p,q,hp,hq,ha,he,hc,_,hm,_,hd,_⟩ := paired_horizon h hh
  refine ⟨P,Q,d,a,unpack p hp,unpack q hq,ha,
    ⟨he.1,he.2.2.2.1,he.2.2.2.2⟩,hc,?_,hd⟩
  change row P (h+1)-row Q (h+1)=_
  have hz : @Range.cap Range.basic h = 6*(48*(h+2))^(4*h+9) := by
    change Range.minimal h * 1 = Range.minimal h
    exact mul_one _
  rw [hm,Book.move,hz,mul_sub,mul_one,←pow_succ]

end RefereeAudit
