import PersBase

/- Turn the pointwise inverse substitution into an equality of
   genuine bivariate integral polynomials after clearing monomials. -/
noncomputable section
namespace Referee.Torus
open Persist Polynomial Reeve Finset
open scoped Classical
set_option maxHeartbeats 1300000

lemma ext {N R : BiPoly}
    (h : ∀ t q : ℂ, t ≠ 0 → q ≠ 0 → ev t q N = ev t q R) : N = R := by
  have hi : (Set.univ \ {(0:ℂ)}).Infinite :=
    Set.infinite_univ.diff (Set.finite_singleton _)
  have he (q : ℂ) (hq : q ≠ 0) : N.map (qe q) = R.map (qe q) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply hi.mono
    intro t ht
    change eval t _ = eval t _
    rw [eval_map,eval_map]
    exact h t q ht.2 hq
  ext1 i
  apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  apply Polynomial.eq_of_infinite_eval_eq
  apply hi.mono
  intro q hq
  change eval q _ = eval q _
  rw [eval_map,eval_map]
  have hc := congrArg (fun A : Polynomial ℂ => A.coeff i) (he q hq.2)
  simp only [coeff_map] at hc
  exact hc

def mon (a b : ℕ) : BiPoly := C (X^b) * X^a
def qDeg (N : BiPoly) : ℕ := N.support.sup (fun i => (N.coeff i).natDegree)
def scale (N : BiPoly) : BiPoly := mon N.natDegree (qDeg N)
def rev (N : BiPoly) : BiPoly :=
  ∑ i ∈ N.support, ∑ j ∈ (N.coeff i).support,
    C (C ((N.coeff i).coeff j)) * mon (N.natDegree-i) (qDeg N-j)

@[simp] lemma ev_mon (a b : ℕ) (t q : ℂ) : ev t q (mon a b) = t^a*q^b := by
  simp [mon,mul_comm]

theorem ev_rev (N : BiPoly) {t q : ℂ} (ht : t≠0) (hq : q≠0) :
    ev t q (rev N) = ev t q (scale N)*ev t⁻¹ q⁻¹ N := by
  have he : ev t⁻¹ q⁻¹ N =
      ∑ i ∈ N.support, (∑ j ∈ (N.coeff i).support,
        (((N.coeff i).coeff j):ℂ) * (q⁻¹)^j) * (t⁻¹)^i := by
    change eval₂ (qe q⁻¹) t⁻¹ N = _
    rw [eval₂_eq_sum,Polynomial.sum]
    apply sum_congr rfl
    intro i _
    congr 1
    change eval₂ (Int.castRingHom ℂ) q⁻¹ (N.coeff i) = _
    rw [eval₂_eq_sum,Polynomial.sum]
    rfl
  rw [he,rev,map_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' := le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)
  rw [map_sum,sum_mul,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ qDeg N :=
    (le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hj)).trans
      (le_sup (f:=fun k => (N.coeff k).natDegree) hi)
  rw [map_mul,ev_C,qe_C,ev_mon,scale,ev_mon,pow_sub₀ t ht hi',pow_sub₀ q hq hj',
      inv_pow,inv_pow]
  ring

end Referee.Torus
