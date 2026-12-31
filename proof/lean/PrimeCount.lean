import CutHeight
import PrimeAmbient
import PrimeTogether

noncomputable section
namespace Persist.Horizon.Audit.Cone.Boundary
open MvPolynomial
open scoped Classical ENat
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

lemma squeeze {d a : ℕ} {x : ℕ∞} (y : WithBot ℕ∞)
    (ha : a ≤ d) (h₀ : a+1 ≤ x)
    (h₁ : (↑x : WithBot ℕ∞) + ↑(d-a) ≤ y) (h₂ : y ≤ ↑(d+1)) :
    x = ↑a+1 ∧ y=↑(d+1) := by
  have e : (a : ℕ∞)+1+↑(d-a) = ↑(d+1) := by
    exact_mod_cast (show a+1+(d-a)=d+1 by omega)
  have hle : x+↑(d-a) ≤ ↑(d+1) := by
    apply WithBot.coe_le_coe.mp
    rw [WithBot.coe_add, WithBot.coe_natCast, WithBot.coe_natCast]
    exact h₁.trans h₂
  have he : x = ↑a+1 := le_antisymm
    ((ENat.add_le_add_iff_right (by simp : (↑(d-a) : ℕ∞)≠⊤)).mp (hle.trans_eq e.symm)) h₀
  refine ⟨he,le_antisymm h₂ ?_⟩
  rw [he,← WithBot.coe_natCast (d-a),← WithBot.coe_add,e,WithBot.coe_natCast] at h₁
  exact h₁

lemma slice {A : Type} [CommRing A] (I : Ideal A) [I.IsPrime] (z₀ : A)
    (h : (Ideal.span {z₀}).radical = I) :
    (↑I.height : WithBot ℕ∞) + hypersurface z₀ ≤ ringKrullDim A := by
  have he : hypersurface z₀ = ringKrullDim (A ⧸ I) := by
    rw [hypersurface,ringKrullDim_quotient,ringKrullDim_quotient,←h,PrimeSpectrum.zeroLocus_radical]
  rw [he]
  exact split_dim _

end Persist.Horizon.Audit.Cone.Boundary
