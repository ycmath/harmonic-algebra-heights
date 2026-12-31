import RaFlip
import StBlocks
import StHullPacket

/-! Reindex the finite numerators themselves. After the transposition,
the outer degree is the harmonic degree. The first b rows have no
negative partner. Each subsequent row is paired with one earlier row. -/
noncomputable section
namespace Persist.Growth.LayerTop
open Reeve Polynomial Finset Partners
open scoped Classical
set_option maxHeartbeats 950000

def term (j n : ℕ) : BiPoly := C (X^n) * X^j

lemma flip_term (j n : ℕ) : flip (C (X^j) * X^n) = term j n := by
  simp only [term,map_mul,map_pow,flip_CX,flip_X,mul_comm]

lemma term_mul (j n k m : ℕ) : term j n * term k m = term (j+k) (n+m) := by
  rw [term,term,term,pow_add,pow_add,map_mul]
  ac_rfl

lemma flip_bn (a b : ℕ) : flip (bn a b) = 1 - term b a := by
  rw [bn,map_sub,map_one,flip_term]

lemma flip_finite {I : Type} [Fintype I] (L : Levels I) :
    flip L.finiteNumerator = ∑ i, term (L.ord i) (L.cost i) := by
  rw [Levels.finiteNumerator,map_sum]
  exact sum_congr rfl fun _ _ => flip_term _ _

end Persist.Growth.LayerTop
