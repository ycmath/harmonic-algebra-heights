import Drop

noncomputable section
namespace Persist.Horizon.Audit.Cone
open MvPolynomial
open scoped Classical ENat
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000

namespace Boundary
variable {A ι : Type} [CommRing A] [Algebra ℝ A]
variable {S T : Finset ι} (φ : A →ₐ[ℝ] Mult ι)

omit [Algebra ℝ A] in
lemma prime_increase {I J : Ideal A} [I.IsPrime] [J.IsPrime] (h : I < J) :
    I.height + 1 ≤ J.height := by
  rw [Ideal.height_eq_primeHeight, Ideal.height_eq_primeHeight]
  exact Ideal.primeHeight_add_one_le_of_lt h

variable (e : Option ι → ℕ) (z₀ : A) (N : ℕ)
    (hp : ∀ i, 0 < e i) (hz : φ z₀ = X none ^ N)
    (shift : ∀ i, φ z₀ * (X i)^e i ∈ φ.range)

include hp hz shift in
theorem cut_length (S : Finset ι) : (S.card : ℕ∞) ≤ (cut φ S).height := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    have lt : cut φ S < cut φ (insert j S) := by
      refine lt_of_le_not_ge (cut_mono φ (Finset.subset_insert ..)) ?_
      obtain ⟨x,hx⟩ := shift (some j)
      change φ x = _ at hx
      have h₀ : x ∈ cut φ (insert j S) := by
        rw [mem_cut,hx,map_mul,map_pow,drop_some,if_pos (Finset.mem_insert_self ..),
          zero_pow (hp _).ne',mul_zero]
      intro h
      have h₁ := (mem_cut φ S x).mp (h h₀)
      rw [hx,hz,map_mul,map_pow,drop_none,map_pow,drop_some,if_neg hj] at h₁
      exact (mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) (pow_ne_zero _ (X_ne_zero _))) h₁
    rw [Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one]
    exact (add_le_add_left ih 1).trans (prime_increase lt)

include hz in
theorem last_step (S : Finset ι) (pos : 0 < N) :
    cut φ S < RingHom.ker ((extract S).comp φ) := by
  refine lt_of_le_not_ge (final_le φ S) ?_
  intro h
  have hz' : z₀ ∈ RingHom.ker ((extract S).comp φ) := by
    change extract S (φ z₀) = 0
    rw [hz,map_pow,extract_zero,zero_pow pos.ne']
  have he := (mem_cut φ S z₀).mp (h hz')
  rw [hz,map_pow,drop_none] at he
  exact pow_ne_zero _ (X_ne_zero _) he

include hp hz shift in
theorem height_low (S : Finset ι) (pos : 0 < N) :
    (S.card:ℕ∞)+1 ≤ (RingHom.ker ((extract S).comp φ)).height := by
  haveI : (RingHom.ker ((extract S).comp φ)).IsPrime := RingHom.ker_isPrime _
  exact (add_le_add_left (cut_length φ e z₀ N hp hz shift S) 1).trans
    (prime_increase (last_step φ z₀ N hz S pos))

end Boundary
end Persist.Horizon.Audit.Cone
