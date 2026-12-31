import Atlas

/-! Support and exceptional powers in the original polynomial algebra.
The support assertion covers every element, including inhomogeneous sums. -/
noncomputable section
namespace Persist.Horizon.Audit.Cone
open GeoJoin Harmonic MvPolynomial CentralJoin
open scoped Classical
set_option maxHeartbeats 1000000

variable {P : Body} {d a : ℕ}

theorem Chart.coeff_fits (c : Chart P a) (f : Big P) (hf : f ∈ algebra P) (n : ℕ) :
    Fits c.e c.J n (f.coeff n) := by
  have hs : f ∈ Submodule.span ℝ (pieces P) := by
    rw [←algebra_span]
    exact hf
  clear hf
  induction hs using Submodule.span_induction with
  | mem f h =>
    obtain ⟨k,j,G,hG,rfl⟩ := h
    rw [Polynomial.coeff_monomial]
    split
    next h => subst k; exact c.fit n j G hG
    next => intro α hα; exact (hα (coeff_zero _)).elim
  | zero =>
    rw [Polynomial.coeff_zero]
    intro α hα
    exact (hα (coeff_zero _)).elim
  | add f g _ _ u v =>
    intro α hα
    rw [Polynomial.coeff_add,coeff_add] at hα
    by_cases h : coeff α (f.coeff n) = 0
    · rw [h,zero_add] at hα
      exact v α hα
    exact u α h
  | smul s f _ u =>
    intro α hα
    apply u
    intro h
    rw [Polynomial.coeff_smul,coeff_smul,h,smul_zero] at hα
    contradiction

theorem Chart.missing (c : Chart P a) (i : P.A) (hi : i ∈ c.J)
    (m : ℕ) (hm : 0 < m) :
    Polynomial.monomial m ((X i : Form P)^(c.e i*m)) ∉ algebra P := by
  intro h
  have w := c.coeff_fits _ h m
  rw [Polynomial.coeff_monomial_same] at w
  let α : P.A →₀ ℕ := Finsupp.single i (c.e i*m)
  have ha : coeff α ((X i : Form P)^(c.e i*m)) ≠ 0 := by
    rw [coeff_X_pow,if_pos rfl]
    exact one_ne_zero
  have he : energy c.e α = (m : ℚ) := by
    rw [energy,Finset.sum_eq_single i]
    · have hp : (c.e i : ℚ) ≠ 0 := by exact_mod_cast (c.pos i).ne'
      rw [show α i = c.e i*m from Finsupp.single_eq_same,Nat.cast_mul,mul_comm,
        mul_div_cancel_right₀ _ hp]
    · intro j _ hj
      rw [show α j=0 from Finsupp.single_eq_of_ne hj,Nat.cast_zero,zero_div]
    simp
  have hz := (w α ha).2 he i hi
  rw [show α i = c.e i*m from Finsupp.single_eq_same] at hz
  exact (Nat.mul_pos (c.pos i) hm).ne' hz

theorem support_and_powers (p : Reader.Family P) (h : Realizes P d a) :
    ∃ c : Chart P a, c.J.card = a ∧
      (∀ f ∈ algebra P, ∀ n, Fits c.e c.J n (Polynomial.coeff f n)) ∧
      (∀ i ∉ c.J, Polynomial.monomial 1 ((X i : Form P)^c.e i) ∈ algebra P) ∧
      (∀ i ∈ c.J, ∀ m : ℕ, 0 < m →
        Polynomial.monomial m ((X i : Form P)^(c.e i*m)) ∉ algebra P) ∧
      (∀ i ∈ c.J, ∀ m : ℕ,
        Polynomial.monomial (m+1) ((X i : Form P)^(c.e i*m)) ∈ algebra P) := by
  obtain ⟨c⟩ := atlas p h
  refine ⟨c,c.count,c.coeff_fits,?_,c.missing,?_⟩
  · intro i hi
    exact Algebra.subset_adjoin ⟨1,_,_,c.present i hi,rfl⟩
  intro i hi m
  exact Algebra.subset_adjoin ⟨m+1,_,_,c.shifts i hi m,rfl⟩

#print axioms support_and_powers
end Persist.Horizon.Audit.Cone
