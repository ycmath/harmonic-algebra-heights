import PrimeBoard

/-! Minimal primes over another principal ideal, along the collapsed face.
    We use lying over only for the integral extension of the image of ψ.
    Krull's principal ideal theorem is applied in the finite polynomial ring,
    without a Noetherian hypothesis on A. -/
noncomputable section
namespace Persist.Horizon.Audit.Cone
open MvPolynomial
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 220000

private theorem lift_image {A κ : Type} [CommRing A] [Algebra ℝ A]
    (ψ : A →ₐ[ℝ] MvPolynomial κ ℝ) (e : κ → ℕ) (hp : ∀ i, 0 < e i)
    (hit : ∀ i, (X i : MvPolynomial κ ℝ)^e i ∈ ψ.range)
    (p : Ideal A) [p.IsPrime] (hk : RingHom.ker ψ ≤ p) :
    ∃ Q : Ideal (MvPolynomial κ ℝ), Q.IsPrime ∧ Ideal.comap ψ Q = p := by
  letI := BoardProof.integral_powers ψ.range e hp hit
  have hl : RingHom.ker ψ.rangeRestrict ≤ p := by rwa [AlgHom.ker_rangeRestrict]
  letI := Ideal.map_isPrime_of_surjective ψ.rangeRestrict_surjective hl
  have he : Ideal.comap ψ.rangeRestrict (Ideal.map ψ.rangeRestrict p) = p := by
    rw [Ideal.comap_map_of_surjective _ ψ.rangeRestrict_surjective,←RingHom.ker_eq_comap_bot,
        sup_eq_left.mpr hl]
  have inj : Function.Injective (algebraMap ψ.range (MvPolynomial κ ℝ)) :=
    fun _ _ h => Subtype.ext h
  have low : Ideal.comap (algebraMap ψ.range (MvPolynomial κ ℝ)) ⊥ ≤
      Ideal.map ψ.rangeRestrict p := by
    rw [←RingHom.ker_eq_comap_bot,(RingHom.injective_iff_ker_eq_bot _).mp inj]
    exact bot_le
  obtain ⟨Q,_,hQ,eq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral _ _ low
  refine ⟨Q,hQ,?_⟩
  change Ideal.comap ψ.rangeRestrict
    (Ideal.comap (algebraMap ψ.range (MvPolynomial κ ℝ)) Q) = p
  rw [eq,he]

private lemma positive_height {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {q : Ideal R} {x : R} (hx : x ≠ 0) (hq : x ∈ q) : 1 ≤ q.height := by
  have h0 : (⊥ : Ideal R) < q := bot_lt_iff_ne_bot.mpr (fun h => hx (by
    rw [h] at hq; exact hq))
  have ht := Ideal.height_strict_mono_of_is_prime h0
  rw [Ideal.height_bot] at ht
  exact Order.one_le_iff_pos.mpr ht

private lemma variable_prime {ι : Type} [Fintype ι] (j : ι)
    (g : MvPolynomial ι ℝ) (hg : g ≠ 0) (q : Ideal (MvPolynomial ι ℝ))
    (hq : q ∈ (Ideal.span {g}).minimalPrimes) (hx : X j ∈ q) :
    Ideal.span {X j} = q := by
  letI : (Ideal.span {(X j : MvPolynomial ι ℝ)}).IsPrime :=
    (Ideal.span_singleton_prime (X_ne_zero j)).mpr MvPolynomial.X_prime
  have height : q.height = 1 := le_antisymm
    (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hq)
    (positive_height hg ((Ideal.span_singleton_le_iff_mem q).mp hq.1.2))
  refine eq_of_le_of_not_lt ((Ideal.span_singleton_le_iff_mem q).mpr hx) (fun lt => ?_)
  have ht := Ideal.height_strict_mono_of_is_prime lt
  rw [height] at ht
  exact not_lt_of_ge (positive_height (X_ne_zero j) (Ideal.subset_span (Set.mem_singleton _))) ht

theorem above {A ι κ : Type} [CommRing A] [IsDomain A] [Algebra ℝ A] [Fintype ι] [Fintype κ]
    (φ : A →ₐ[ℝ] MvPolynomial ι ℝ) (hi : Function.Injective φ)
    (ψ : A →ₐ[ℝ] MvPolynomial κ ℝ) (e : κ → ℕ) (hp : ∀ i, 0 < e i)
    (hit : ∀ i, (MvPolynomial.X i : MvPolynomial κ ℝ)^e i ∈ ψ.range)
    (z : A) (j : ι) (π : MvPolynomial ι ℝ →ₐ[ℝ] MvPolynomial κ ℝ)
    (comp : ψ = π.comp φ) (hj : π (MvPolynomial.X j) = 0)
    (back : ∀ x, ψ x=0 → MvPolynomial.X j ∣ φ x)
    (N : ℕ) (hz : φ z = MvPolynomial.X j ^ N) (f : A) (hf : f ≠ 0)
    (p : Ideal A) (h : p ∈ (Ideal.span ({f} : Set A)).minimalPrimes) (contains : z ∈ p)
    (hker : (Ideal.span {z}).radical = RingHom.ker ψ) : p = RingHom.ker ψ := by
  letI : p.IsPrime := h.1.1
  have hk : RingHom.ker ψ ≤ p := by
    rw [←hker]
    exact h.1.1.isRadical.radical_le_iff.mpr ((Ideal.span_singleton_le_iff_mem p).mpr contains)
  obtain ⟨Q,hQ,he⟩ := lift_image ψ e hp hit p hk
  letI := hQ
  letI : (Ideal.comap π Q).IsPrime := Ideal.IsPrime.comap π
  have hc : Ideal.comap φ (Ideal.comap π Q) = p := by
    rw [comp] at he
    exact he
  have low : Ideal.span {φ f} ≤ Ideal.comap π Q := by
    rw [Ideal.span_singleton_le_iff_mem,← Ideal.mem_comap (f:=φ),hc]
    exact (Ideal.span_singleton_le_iff_mem p).mp h.1.2
  obtain ⟨q,hq,hle⟩ := Ideal.exists_minimalPrimes_le low
  letI : q.IsPrime := hq.1.1
  have c : Ideal.comap φ q = p := by
    have l : Ideal.comap φ q ≤ p := (Ideal.comap_mono hle).trans_eq hc
    refine le_antisymm l (h.2 ⟨Ideal.IsPrime.comap φ,?_⟩ l)
    rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_comap]
    exact (Ideal.span_singleton_le_iff_mem q).mp hq.1.2
  have hz' : φ z ∈ q := Ideal.mem_comap.mp (c.symm ▸ contains : z ∈ Ideal.comap φ q)
  rw [hz] at hz'
  have eq := variable_prime j _ ((map_ne_zero_iff φ hi).mpr hf) q hq
    (hq.1.1.mem_of_pow_mem N hz')
  rw [←eq] at c
  rw [←c]
  ext x
  rw [Ideal.mem_comap,Ideal.mem_span_singleton,RingHom.mem_ker]
  refine ⟨fun hdiv => ?_,back x⟩
  obtain ⟨u,hu⟩ := hdiv
  rw [comp,AlgHom.comp_apply,hu,map_mul,hj,zero_mul]

end Persist.Horizon.Audit.Cone
