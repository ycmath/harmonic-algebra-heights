import VeScore

noncomputable section
namespace Persist.Cap
open GeoJoin Harmonic Growth Finset
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 225000

namespace Cut
open Growth.Parity

variable {P : Body} {S : Finset P.V} {c d : P.V → ℝ}

lemma unique (h : AffineIndependent ℝ (node P)) (hs : ∑ i,c i=∑ i,d i)
    (he : ∀ j, ∑ i,c i*node P i j=∑ i,d i*node P i j) : c=d := by
  have hw : ∀ i,(c-d) i = 0 := by
    apply (ind_iff P).mp h
    · simp [sum_sub_distrib,hs]
    intro j
    simp [sub_mul,sum_sub_distrib,he]
  exact sub_eq_zero.mp (funext hw)

end Cut

end Persist.Cap
