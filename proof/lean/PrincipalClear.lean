import NoethPoly

/-! Contracting a principal ideal up to radical.

The common multiplier need not be a nonzero divisor. The polynomial equation
is used on a high power of an ambient quotient, without cancelling that multiplier.
-/
noncomputable section
namespace Persist.Horizon.Audit.Cone
open MvPolynomial
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000

private lemma clear_powers {ι : Type} [Fintype ι] {R : Type} [CommRing R]
    [Algebra ℝ R] (B : Subalgebra ℝ R) (Z : R) (u : ι → R)
    (shift : ∀ i, ∀ m : ℕ, Z * (u i)^m ∈ B) (t : Algebra.adjoin ℝ (Set.range u)) :
    Z^(Fintype.card ι) * (t:R) ∈ B := by
  rcases t with ⟨v,ht⟩
  change Z ^ Fintype.card ι * v ∈ B
  rw [Algebra.adjoin_range_eq_range_aeval,AlgHom.mem_range] at ht
  obtain ⟨P,rfl⟩ := ht
  induction P using MvPolynomial.induction_on' with
  | monomial d r =>
    have hprod := B.prod_mem (t := Finset.univ)
      (f := fun i => Z * (u i)^(d i)) (fun i _ => shift i (d i))
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ] at hprod
    rw [MvPolynomial.aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      mul_left_comm]
    exact B.mul_mem (B.algebraMap_mem r) hprod
  | add p q hp hq =>
    rw [map_add,mul_add]
    exact B.add_mem hp hq

private lemma scaled_term {R : Type} [CommRing R]
    (z y c : R) (N k i : ℕ) (hi : i < k) :
    (z^(N+1))^k * (c * (y^(N+1))^i) =
      z * ((z^N * c) * ((z*y)^(N+1))^i * (z^(N+1))^(k-(i+1))) := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hi
  rw [show k = i+1+r from hr,Nat.add_sub_cancel_left,pow_add,pow_succ,
    mul_pow,mul_pow,pow_succ z N]
  ring

/-- The coefficients of the integral equation need not lie in the image.
    Multiplication by the same N-th power clears every one of them. -/
private lemma clear_integral {A R : Type} [CommRing A] [CommRing R] [Algebra ℝ A]
    [Algebra ℝ R] (φ : A →ₐ[ℝ] R) (hi : Function.Injective φ)
    (S : Subalgebra ℝ R) (z f : A) (y : R) (h : φ f = φ z * y) (N : ℕ)
    (hs : ∀ c : S, φ z ^ N * (c:R) ∈ φ.range)
    (hy : IsIntegral S (y^(N+1))) :
    f ∈ (Ideal.span ({z} : Set A)).radical := by
  obtain ⟨P,hm,hzero⟩ := hy
  change Polynomial.aeval (y^(N+1)) P = 0 at hzero
  rw [Polynomial.aeval_eq_sum_range,Finset.sum_range_succ,
    hm.coeff_natDegree,one_smul] at hzero
  let w : ℕ → R := fun i => (φ z ^ N * (P.coeff i:R)) *
    ((φ f)^(N+1))^i * (φ z ^ (N+1))^(P.natDegree-(i+1))
  have hw (i : ℕ) : w i ∈ φ.range := by
    apply φ.range.mul_mem
    · exact φ.range.mul_mem (hs _) (φ.range.pow_mem
        (φ.range.pow_mem (show φ f ∈ φ.range from ⟨f,rfl⟩) _) _)
    exact φ.range.pow_mem (φ.range.pow_mem (show φ z ∈ φ.range from ⟨z,rfl⟩) _) _
  have hsum : (φ z ^ (N+1))^P.natDegree *
      (∑ i ∈ Finset.range P.natDegree, P.coeff i • (y^(N+1))^i) =
      φ z * ∑ i ∈ Finset.range P.natDegree, w i := by
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi'
    dsimp only [w]
    rw [h,Algebra.smul_def]
    exact scaled_term (φ z) y (P.coeff i:R) N P.natDegree i (Finset.mem_range.mp hi')
  have hclear : -(∑ i ∈ Finset.range P.natDegree, w i) ∈ φ.range :=
    φ.range.neg_mem (φ.range.sum_mem (fun i _ => hw i))
  obtain ⟨b,hb⟩ := (AlgHom.mem_range φ).mp hclear
  refine ⟨(N+1)*P.natDegree,Ideal.mem_span_singleton.mpr ⟨b,hi ?_⟩⟩
  rw [map_pow,map_mul,hb,mul_neg,←hsum,h,pow_mul,mul_pow,mul_pow,
      eq_neg_of_add_eq_zero_left hzero]
  ring

theorem contract {A ι : Type} [CommRing A] [Algebra ℝ A] [Fintype ι]
    (φ : A →ₐ[ℝ] MvPolynomial ι ℝ) (hi : Function.Injective φ)
    (e : ι → ℕ) (hp : ∀ i, 0 < e i) (z : A)
    (shift : ∀ i, ∀ m : ℕ, φ z * ((MvPolynomial.X i : MvPolynomial ι ℝ)^e i)^m ∈ φ.range)
    (f : A) (h : φ z ∣ φ f) : f ∈ (Ideal.span ({z} : Set A)).radical := by
  let u : ι → MvPolynomial ι ℝ := fun i => X i ^ e i
  let S := Algebra.adjoin ℝ (Set.range u)
  letI : Algebra.IsIntegral S (MvPolynomial ι ℝ) :=
    Frame.integral_variables S e hp (fun i => Frame.integral_member S
      (Algebra.subset_adjoin (Set.mem_range_self (f := u) i)))
  obtain ⟨y,hy⟩ := h
  exact clear_integral φ hi S z f y hy (Fintype.card ι)
    (clear_powers φ.range (φ z) u shift) (Algebra.IsIntegral.isIntegral _)

end Persist.Horizon.Audit.Cone
