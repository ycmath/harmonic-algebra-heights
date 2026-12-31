import ConeFrame

/-! An injective integral algebra map preserves Krull dimension.
For the ascending bound, lift one strict inclusion at a time. The
induction uses a finite bound on coheight and works also when some
primes have infinite coheight. No Noetherian assumption is used. -/
noncomputable section
namespace Persist.Horizon.Audit.Cone.BoardProof
open scoped Classical ENat
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]

theorem strict_contraction : StrictMono (PrimeSpectrum.comap (algebraMap R S)) := by
  intro p q hpq
  obtain ⟨hl,x,hx,hn⟩ := SetLike.lt_iff_le_and_exists.mp
    ((PrimeSpectrum.asIdeal_lt_asIdeal p q).mpr hpq)
  exact (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp
    (Ideal.comap_lt_comap_of_integral_mem_sdiff hl ⟨hx,hn⟩
      (Algebra.IsIntegral.isIntegral (R:=R) x))

theorem step_up {q : PrimeSpectrum S} {p : PrimeSpectrum R}
    (h : PrimeSpectrum.comap (algebraMap R S) q < p) :
    ∃ q' : PrimeSpectrum S, q < q' ∧ PrimeSpectrum.comap (algebraMap R S) q' = p := by
  obtain ⟨Q,hQ,hp,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p.asIdeal q.asIdeal
    ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr h.le)
  let q' : PrimeSpectrum S := ⟨Q,hp⟩
  have eq : PrimeSpectrum.comap (algebraMap R S) q' = p := PrimeSpectrum.ext he
  refine ⟨q',lt_of_le_of_ne ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mp hQ) ?_,eq⟩
  intro hz
  exact h.ne (by rw [hz,eq])

theorem lift_coheight (q : PrimeSpectrum S) (n : ℕ) (hn : Order.coheight q ≤ n) :
    Order.coheight (PrimeSpectrum.comap (algebraMap R S) q) ≤ n := by
  induction n generalizing q with
  | zero =>
    apply Order.coheight_le_coe_iff.mpr
    intro p hp
    obtain ⟨q',hle,_⟩ := step_up hp
    have h := Order.coheight_le_coe_iff.mp hn q' hle
    simp at h
  | succ n ih =>
    apply Order.coheight_le_coe_iff.mpr
    intro p hp
    obtain ⟨q',hle,rfl⟩ := step_up hp
    have h := Order.coheight_le_coe_iff.mp hn q' hle
    rw [Nat.cast_succ,ENat.lt_add_one_iff (by simp)] at h ⊢
    exact ih q' h

theorem lift_coheight_le (q : PrimeSpectrum S) :
    Order.coheight (PrimeSpectrum.comap (algebraMap R S) q) ≤ Order.coheight q := by
  cases he : Order.coheight q with
  | top => exact le_top
  | coe n => exact lift_coheight q n he.le

theorem dimension_eq (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim R = ringKrullDim S := by
  refine le_antisymm ?_ (Order.krullDim_le_of_strictMono _ strict_contraction)
  rw [ringKrullDim,Order.krullDim_eq_iSup_coheight]
  apply iSup_le
  intro p
  have low : Ideal.comap (algebraMap R S) (⊥ : Ideal S) ≤ p.asIdeal := by
    rw [←RingHom.ker_eq_comap_bot,(RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  obtain ⟨Q,_,hQ,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p.asIdeal ⊥ low
  let q : PrimeSpectrum S := ⟨Q,hQ⟩
  have eq : PrimeSpectrum.comap (algebraMap R S) q = p := PrimeSpectrum.ext he
  rw [←eq]
  exact (WithBot.coe_mono (lift_coheight_le q)).trans (Order.coheight_le_krullDim q)

end Persist.Horizon.Audit.Cone.BoardProof
