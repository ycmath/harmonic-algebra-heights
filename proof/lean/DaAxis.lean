import DaFaces

noncomputable section
namespace Persist.CentralJoin
open GeoJoin Harmonic Harmonic.Face MvPolynomial Finset
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 225000
variable {P Q : Body}

private lemma three_values {f : Polynomial ℝ} (hf : f.natDegree < 3)
    (h₀ : f.eval 0=0) (h₁ : f.eval 1=0) (h₂ : f.eval (-1)=0)
    (a : ℕ) (ha : a=1 ∨ a=2) : f.coeff a=0 := by
  rw [Polynomial.eval_eq_sum_range' hf] at h₀ h₁ h₂
  norm_num [Finset.sum_range_succ] at h₀ h₁ h₂
  rcases ha with rfl|rfl <;> linarith

/-- The middle point makes the axis square available at height one. -/
theorem axis_power (p : Quant P) (q : Quant Q) (a : ℕ) (ha : a=1 ∨ a=2) :
    term P Q ^ a ∈ part (D P Q) 1 a := by
  refine ⟨?_,?_⟩
  · exact isHomogeneous_X_pow ..
  intro H hd hz
  change Stack.Mp (Option (P.A ⊕ Q.A)) at H
  let f := Polynomial.map (eval (0 : P.A ⊕ Q.A → ℝ)) (optionEquivLeft ℝ (P.A ⊕ Q.A) H)
  have hl : f.natDegree < 3 := by
    apply lt_of_le_of_lt Polynomial.natDegree_map_le
    rw [natDegree_optionEquivLeft]
    exact lt_of_le_of_lt ((degreeOf_le_totalDegree ..).trans hd) (by omega)
  have sites (u : ℤ) (hu : -1 ≤ u) (hv : u ≤ 1) : f.eval (u:ℝ)=0 := by
    unfold f
    rw [←optionEquivLeft_elim_eval ℝ (P.A ⊕ Q.A)]
    have he : inside (D P Q) 1 (pack P Q u 0 0) := by
      rw [inside_iff p q,pack_none,fst_pack,snd_pack]
      exact ⟨0,0,by omega,by omega,inside_zero P,inside_zero Q⟩
    have hh := hz _ he
    have hcc : (fun i => (pack P Q u 0 0 i : ℝ)) =
        (fun i : Option (P.A ⊕ Q.A) => i.elim (u:ℝ) (0:P.A ⊕ Q.A → ℝ)) := by
      funext i
      rcases i with _|(_|_) <;> simp [pack]
    rw [hcc] at hh
    exact hh
  have h : f.coeff a=0 :=
    three_values hl (by simpa using sites 0 (by decide) (by decide))
      (by simpa using sites 1 (by decide) (by decide))
      (by simpa using sites (-1) (by decide) (by decide)) a ha
  unfold f at h
  rw [Polynomial.coeff_map,eval_zero,constantCoeff_eq] at h
  change Moments.test H ((X (none:Option (P.A ⊕ Q.A))) ^ a)=0
  rw [show (X (none:Option (P.A ⊕ Q.A)) : Stack.Mp (Option (P.A ⊕ Q.A))) ^ a =
      Stack.put a (1 : Stack.Mp (P.A ⊕ Q.A)) by simp [Stack.put_eq],
    Stack.dual_column,show (1 : Stack.Mp (P.A ⊕ Q.A))=
       monomial (0 : (P.A ⊕ Q.A) →₀ ℕ) 1 by simp,Moments.test_monomial]
  change _ * (_ * coeff 0 ((optionEquivLeft ℝ (P.A ⊕ Q.A) H).coeff a)) = 0
  rw [h,mul_zero,mul_zero]

theorem unit_part (p : Quant P) (q : Quant Q) :
    term P Q ∈ part (D P Q) 1 1 := by simpa only [pow_one] using axis_power p q 1 (.inl rfl)
theorem square_part (p : Quant P) (q : Quant Q) :
    term P Q ^ 2 ∈ part (D P Q) 1 2 := axis_power p q 2 (.inr rfl)

end Persist.CentralJoin
