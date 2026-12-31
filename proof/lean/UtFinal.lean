import UkLow

/-! Finite integer expansions on a band. For zero evaluation at one,
replace every power by its difference with the bottom power. Telescoping
these differences uses exactly the allowed adjacent moves. -/
noncomputable section
namespace Persist.Horizon.Book
open Finset
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

private lemma power_expansion (p : Pol) :
    p = ∑ i ∈ p.support, p.coeff i • q^i := by
  simpa only [q,Polynomial.smul_eq_C_mul] using p.as_sum_support_C_mul_X_pow

private lemma difference_expansion (p u : Pol) (e : p.eval 1 = 0) :
    p = ∑ i ∈ p.support, p.coeff i • (q^i-u) := by
  have hs : (∑ i ∈ p.support, p.coeff i) = 0 := by
    have h := congrArg (Polynomial.evalRingHom (1:ℤ)) p.as_sum_support_C_mul_X_pow
    simpa [e] using h.symm
  simp only [smul_sub,sum_sub_distrib,←sum_smul,hs,zero_smul,sub_zero]
  exact power_expansion p

private lemma power_difference (V : Submodule ℤ Pol) (lo hi : ℕ)
    (h : ∀ j, lo≤j → j≤hi → move j ∈ V)
    (i : ℕ) (hl : lo+1 ≤ i) (hr : i≤hi+2) : q^i-q^(lo+1) ∈ V := by
  induction i, hl using Nat.le_induction with
  | base => rw [sub_self];exact V.zero_mem
  | succ i hi' ih =>
    have hh := h (i-1) (by omega) (by omega)
    rw [move,Nat.sub_add_cancel (by omega : 1 ≤ i),mul_sub,mul_one,←pow_succ] at hh
    have he := V.add_mem hh (ih (by omega))
    rwa [sub_add_sub_cancel] at he

theorem span_moves (V : Submodule ℤ Pol) (lo hi : ℕ) (p : Pol)
    (h : ∀ j, lo≤j → j≤hi → move j ∈ V) (e : p.eval 1 = 0)
    (hs : ∀ j, j≤lo ∨ hi+2<j → p.coeff j = 0) : p ∈ V := by
  rw [difference_expansion p (q^(lo+1)) e]
  refine V.sum_mem fun i hi' => V.smul_mem _ ?_
  have hn := mt (hs i) (Polynomial.mem_support_iff.mp hi')
  exact power_difference V lo hi h i (by omega) (by omega)

theorem span_tail (V : Submodule ℤ Pol) (d : ℕ) (p : Pol)
    (h : ∀ j, d/6≤j → j≤d-1 → q^(d+j) ∈ V) (hd : 12≤d)
    (hs : TailBand d p) : p ∈ V := by
  rw [power_expansion p]
  refine V.sum_mem fun i hi => V.smul_mem _ ?_
  have hn := mt (hs i) (Polynomial.mem_support_iff.mp hi)
  have hx : i+1≤d+d := by omega
  have he := h (i-d) (by omega) (by omega)
  rwa [Nat.add_sub_of_le (by omega : d ≤ i)] at he

end Persist.Horizon.Book
