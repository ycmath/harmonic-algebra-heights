import UpDelta

/-! Equality under a coefficient homomorphism propagates through the
logarithmic derivative. The two applications are evaluation at one
and reduction modulo a power of the grading variable. -/
noncomputable section
namespace Persist.Horizon.Book
open PowerSeries Finset
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 210000

namespace Support

lemma jet_congr {R : Type} [CommRing R] (φ : Pol →+* R)
    {F G : PS} (hf : constantCoeff F=1) (hg : constantCoeff G=1)
    (h : ∀ n, φ (cf n F) = φ (cf n G)) (n : ℕ) :
    φ (cf n (jet F))=φ (cf n (jet G)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [jet_rec F hf,jet_rec G hg,map_sub,map_sub,map_mul,map_mul,h n,map_sum,map_sum]
    congr 1
    exact sum_congr rfl (fun i hi => by
      rw [map_mul,map_mul,h (n-i),ih i (mem_range.mp hi)])

lemma signal_map {R : Type} [CommRing R] (φ : Pol →+* R)
    (d : ℕ) (l : Word) (h : ∀ n, φ (cf (d*n) (deltaCore * word l)) = 0) (n : ℕ) :
    φ (coeffSignal d n l) = 0 := by
  rw [coeffSignal,signal,map_sub,map_sub,sub_eq_zero]
  refine jet_congr φ (output_zero ..) (output_zero ..) ?_ n
  intro i
  rw [output,output,extract_cf,extract_cf]
  have e := h i
  rwa [deltaCore,sub_mul,map_sub,map_sub,sub_eq_zero] at e

lemma signal_dvd (d k : ℕ) (l : Word)
    (h : ∀ n, q^k ∣ cf (d*n) (deltaCore * word l)) (n : ℕ) :
    q^k ∣ coeffSignal d n l := by
  let I : Ideal Pol := Ideal.span {q^k}
  have he : ∀ x : Pol, Ideal.Quotient.mk I x = 0 ↔ q^k ∣ x :=
    fun _ => Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  exact (he _).mp (signal_map (Ideal.Quotient.mk I) d l
    (fun m => (he _).mpr (h m)) n)

end Support

theorem vanishes (d n : ℕ) (l : Word) : (coeffSignal d n l).eval 1=0 := by
  change (Polynomial.evalRingHom (1:ℤ)) (coeffSignal d n l) = 0
  refine Support.signal_map _ _ _ ?_ _
  intro i
  rw [delta_form,mul_assoc,mul_assoc,cf,coeff_C_mul]
  simp [q]

end Persist.Horizon.Book
