import ConeFrame

/-! A chain of length n in the spectrum of an algebra over a field
yields a polynomial algebra in n variables surviving modulo the first
prime. No finite generation or Noetherian assumption is needed. -/
noncomputable section
namespace Persist.Horizon.Audit.Cone
open scoped Classical ENat
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000

namespace AmbientProof
open Polynomial
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B]

/-- The new variable is chosen in the larger prime but outside the
smaller one. Reducing at the larger prime tests a constant coefficient.
At the smaller prime primality lets us cancel the new variable. -/
lemma prepend (P Q : Ideal A) [P.IsPrime] (h : P ≤ Q)
    (u : A) (hu : u ∈ Q) (hu' : u ∉ P)
    (f : B →ₐ[K] A) (hf : ∀ b, f b ∈ Q → b=0) :
    ∀ g : B[X], aevalTower f u g ∈ P → g=0 := by
  intro g
  induction g using Polynomial.recOnHorner with
  | M0 => exact fun _ => rfl
  | MC p a hz ha _ =>
    intro he
    have hp : aevalTower f u p ∈ Q := by
      obtain ⟨q,hq⟩ := X_dvd_iff.mpr hz
      rw [hq,map_mul,aevalTower_X]
      exact Q.mul_mem_right _ hu
    rw [map_add,aevalTower_C] at he
    have hc := Q.sub_mem (h he) hp
    rw [add_sub_cancel_left] at hc
    exact (ha (hf a hc)).elim
  | MX p _ ih =>
    intro he
    rw [map_mul,aevalTower_X] at he
    have hp := (Ideal.IsPrime.mem_or_mem (I:=P) inferInstance he).resolve_right hu'
    rw [ih hp,zero_mul]

/-- The source polynomial algebra stays injective after reduction at
the first prime of the chain. The tail supplies the coefficient algebra. -/
theorem independent_chain (K : Type) [Field K] [Algebra K A]
    (n : ℕ) (p : Fin (n+1) → PrimeSpectrum A) (hp : StrictMono p) :
    ∃ f : MvPolynomial (Fin n) K →ₐ[K] A, ∀ g, f g ∈ (p 0).asIdeal → g=0 := by
  induction n with
  | zero =>
    let e := MvPolynomial.isEmptyAlgEquiv K (Fin 0)
    refine ⟨(Algebra.ofId K A).comp e.toAlgHom,?_⟩
    intro g hg
    by_contra h
    have hn : e g ≠ 0 := by
      intro he
      apply h
      exact e.injective (he.trans (map_zero e).symm)
    exact (p 0).asIdeal.notMem_of_isUnit ((IsUnit.mk0 _ hn).map (Algebra.ofId K A)) hg
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih (p ∘ Fin.succ) (hp.comp Fin.strictMono_succ)
    have h : (p 0).asIdeal < (p (Fin.succ 0)).asIdeal :=
      (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr (hp (Fin.succ_pos _))
    obtain ⟨hPQ,u,hu,hu'⟩ := SetLike.lt_iff_le_and_exists.mp h
    let e := MvPolynomial.finSuccEquiv K n
    refine ⟨(Polynomial.aevalTower f u).comp e.toAlgHom,?_⟩
    intro g he
    have hz := prepend _ _ hPQ u hu hu' f hf (e g) he
    exact e.injective (hz.trans (map_zero e).symm)

theorem chain_length {ι : Type} [Fintype ι]
    (φ : A →ₐ[K] MvPolynomial ι K) (hi : Function.Injective φ)
    (s : LTSeries (PrimeSpectrum A)) :
    s.length ≤ Fintype.card ι := by
  obtain ⟨f,hf⟩ := independent_chain K s.length s.toFun s.strictMono
  have hinj : Function.Injective f := by
    intro x y h
    apply sub_eq_zero.mp
    apply hf
    rw [map_sub,h,sub_self]
    exact Ideal.zero_mem _
  have h := trdeg_le_of_injective (φ.comp f) (hi.comp hinj)
  rw [MvPolynomial.trdeg_of_isDomain,MvPolynomial.trdeg_of_isDomain,
    Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_fintype,Cardinal.mk_fintype,
    Fintype.card_fin] at h
  exact_mod_cast h

theorem ambient_field {ι : Type} [Fintype ι]
    (φ : A →ₐ[K] MvPolynomial ι K) (hi : Function.Injective φ) :
    ringKrullDim A ≤ ↑(Fintype.card ι) := by
  rw [ringKrullDim,Order.krullDim]
  apply iSup_le
  intro s
  exact_mod_cast chain_length φ hi s

end AmbientProof

theorem ambient_le {A ι : Type} [CommRing A] [IsDomain A] [Algebra ℝ A] [Fintype ι]
    (φ : A →ₐ[ℝ] MvPolynomial ι ℝ) (hi : Function.Injective φ) :
    ringKrullDim A ≤ ↑(Fintype.card ι) :=
  AmbientProof.ambient_field φ hi

theorem split_dim {A : Type} [CommRing A] (I : Ideal A) [I.IsPrime] :
    (↑I.height : WithBot ℕ∞) + ringKrullDim (A ⧸ I) ≤ ringKrullDim A := by
  let p : PrimeSpectrum A := ⟨I,inferInstance⟩
  haveI : Nonempty (PrimeSpectrum A) := ⟨p⟩
  have he : PrimeSpectrum.zeroLocus (I : Set A) = Set.Ici p := by
    ext q
    rw [PrimeSpectrum.mem_zeroLocus,Set.mem_Ici]
    exact PrimeSpectrum.asIdeal_le_asIdeal p q
  rw [ringKrullDim_quotient,he,←Order.coheight_eq_krullDim_Ici p,
    Ideal.height_eq_primeHeight,←WithBot.coe_add,ringKrullDim,
    Order.krullDim_eq_iSup_height_add_coheight_of_nonempty,WithBot.coe_le_coe]
  exact le_iSup (fun x : PrimeSpectrum A => Order.height x + Order.coheight x) p

end Persist.Horizon.Audit.Cone
