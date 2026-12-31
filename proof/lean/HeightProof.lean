import PrimeAbove
import PrimeAway
import PrimeCount

/-! The degree obstruction equals the maximum excess in Krull's
    principal ideal bound. The ambient harmonic algebra need not be
    Noetherian. The proof uses the polynomial model only as an overring. -/
noncomputable section
namespace Persist.Horizon.Audit.Cone.Boundary
open MvPolynomial
open scoped Classical ENat
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

variable {A : Type} [CommRing A]

def principalHeights (B : Type) [CommRing B] : Set ℕ∞ :=
  {x | ∃ (f : B) (p : Ideal B), f ≠ 0 ∧
         p ∈ (Ideal.span ({f} : Set B)).minimalPrimes ∧ p.height = x}

structure Profile (z₀ : A) (d a : ℕ) : Prop where
  nonzero : z₀ ≠ 0
  dimension : ringKrullDim A = ↑(d+1)
  slice_dim : hypersurface z₀ = ↑(d-a)
  prime : (Ideal.span ({z₀} : Set A)).radical.IsPrime
  height : (Ideal.span ({z₀} : Set A)).radical.height = ↑a+1
  dichotomy : ∀ (f : A) (p : Ideal A), f ≠ 0 →
    p ∈ (Ideal.span ({f} : Set A)).minimalPrimes →
    (z₀ ∈ p ∧ p=(Ideal.span ({z₀} : Set A)).radical) ∨
    (z₀ ∉ p ∧ p.height ≤ 1)

theorem Profile.greatest {z₀ : A} {d a : ℕ} (h : Profile z₀ d a) :
    IsGreatest (principalHeights A) (↑a+1) := by
  haveI := h.prime
  constructor
  · refine ⟨z₀,_,h.nonzero,?_,h.height⟩
    rw [←Ideal.radical_minimalPrimes,Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton _
  rintro x ⟨f,p,hf,hp,rfl⟩
  rcases h.dichotomy f p hf hp with ⟨_,rfl⟩|⟨_,h'⟩
  · exact h.height.le
  exact h'.trans (le_add_self)

variable {ι : Type} [Fintype ι] [IsDomain A] [Algebra ℝ A]

theorem full_profile (φ : A →ₐ[ℝ] Mult ι) (hi : Function.Injective φ)
    (e : Option ι → ℕ) (hp : ∀ i, 0 < e i) (z₀ : A)
    (shift : ∀ i, ∀ m : ℕ, φ z₀ * ((X i : Mult ι)^e i)^m ∈ φ.range)
    (S : Finset ι) (N : ℕ) (hN : 0 < N) (hz : φ z₀ = X none ^ N)
    (hback : ∀ f, extract S (φ f)=0 → X none ∣ φ f)
    (b : Kept S → ℕ) (hb : ∀ i,0 < b i)
    (hit : ∀ i, (X i : MvPolynomial (Kept S) ℝ)^b i ∈ ((extract S).comp φ).range) :
    Profile z₀ (Fintype.card ι) S.card := by
  let ψ := (extract S).comp φ
  have hi' : φ z₀ ≠ 0 := hz.symm ▸ pow_ne_zero _ (X_ne_zero none)
  have hzero : ψ z₀ = 0 := by
    rw [show ψ z₀ = extract S (φ z₀) from rfl,hz,map_pow,extract_zero,zero_pow hN.ne']
  have hker := contraction φ hi e hp z₀ shift ψ hzero (fun f hf =>
    ⟨N,by rw [map_pow,hz]; exact pow_dvd_pow_of_dvd (hback f hf) _⟩)
  haveI : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime _
  have hq := collapse_dim ψ b hb hit z₀ hker
  have hK : Fintype.card (Kept S) = Fintype.card ι - S.card :=
    (Fintype.card_subtype_compl (fun i => i ∈ S)).trans
      (congrArg (Fintype.card ι - ·) (Fintype.card_coe S))
  rw [hK] at hq
  have ht := slice _ z₀ hker
  rw [hq] at ht
  have hhi := ambient_le φ hi
  rw [Fintype.card_option] at hhi
  have hh (i : Option ι) : φ z₀ * (X i)^e i ∈ φ.range := by
    simpa only [pow_one] using shift i 1
  have hl := height_low φ e z₀ N hp hz hh S hN
  obtain ⟨he,hd⟩ := squeeze (ringKrullDim A) (Finset.card_le_univ S) hl ht hhi
  refine ⟨(map_ne_zero_iff φ hi).mp hi',hd,hq,by rw [hker]; infer_instance,
      hker.symm ▸ he,?_⟩
  intro f p hn hm
  by_cases h : z₀ ∈ p
  · exact Or.inl ⟨h,(above φ hi ψ b hb hit z₀ none (extract S) rfl
      (extract_zero S) hback N hz f hn p hm h hker).trans hker.symm⟩
  exact Or.inr ⟨h,away φ hi e hp z₀ hh f p hm h⟩
end Persist.Horizon.Audit.Cone.Boundary
