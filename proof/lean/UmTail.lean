import UlBox

/-! Under the strict cutoff i < d, the surviving grade of a regular
label of cost i and size b at height n is d*n-1-i+b. -/
noncomputable section
namespace Persist.Horizon.Book
open Finset
open scoped Classical
set_option maxHeartbeats 2400000

lemma selected (d a b : ℕ) :
    (∑ i ∈ range d, q^(2*d-1-i) * cf i (mono a b)) =
      if a < d then q^(2*d-1-a+b) else 0 := by
  simp only [mono_cf,mul_ite,mul_zero,←pow_add,sum_ite_eq',mem_range]

lemma shift_exponent (d n a b j : ℕ) (ha : a < d) (hn : 2 ≤ n) :
    j = d*(n-2)+(2*d-1-a+b) ↔ j+1+a = d*n+b := by
  have h : d*n = d*(n-2)+2*d := by
    rw [mul_comm 2,← Nat.mul_add,Nat.sub_add_cancel hn]
  omega

lemma shifted_term (d n a b j : ℕ) (hn : 2 ≤ n) :
    (q^(d*(n-2)) * (∑ i ∈ range d, q^(2*d-1-i) * cf i (mono a b))).coeff j =
    if a < d ∧ j+1+a = d*n+b then (1 : ℤ) else 0 := by
  rw [selected]
  by_cases ha : a < d
  · rw [if_pos ha,←pow_add,Polynomial.coeff_X_pow]
    simp only [ha,true_and,shift_exponent d n a b j ha hn]
  simp [ha]

lemma tail_count {σ : Type} [Fintype σ] (d n j : ℕ) (hn : 2 ≤ n)
    (cost : (σ → ℕ) → ℕ) (hb : ∀ x, size x ≤ 2*cost x)
    (F : PS) (hF : Same d (bundle d cost) F) :
    (q^(d*(n-2)) * ∑ i ∈ range d, q^(2*d-1-i) * cf i F).coeff j =
      (Nat.card {x : σ → ℕ // cost x < d ∧ j+1+cost x = d*n+size x} : ℤ) := by
  have he : (∑ i ∈ range d, q^(2*d-1-i) * cf i F) =
      ∑ v : Grid σ d, ∑ i ∈ range d,
        q^(2*d-1-i) * cf i (mono (cost (expand v)) (size (expand v))) := by
    rw [sum_comm (s := (univ : Finset (Grid σ d)))]
    refine sum_congr rfl (fun i hi => ?_)
    rw [←hF i (mem_range.mp hi).le,bundle,map_sum,mul_sum]
  rw [he,mul_sum,Polynomial.finset_sum_coeff,←grid_count d _
    (fun x h => (hb x).trans (Nat.mul_le_mul_left _ h.1.le))]
  exact sum_congr rfl (fun v _ => shifted_term _ _ _ _ _ hn)

end Persist.Horizon.Book
