import StBlocks
import StHullPacket

/-! Every integral cell splits into the indicated number of tips
together with ordinary points in the simplex below the upper face. -/
noncomputable section
namespace Persist.Layers
open GeoJoin Finset Extension
open scoped Classical
set_option maxHeartbeats 2200000
variable {d : Data} {m n : ℕ}

namespace Integral

lemma take_bounded {ι : Type} (s : Finset ι) (f : ι → ℕ) (n : ℕ)
    (hn : n ≤ ∑ i ∈ s, f i) :
    ∃ g : ι → ℕ, g ≤ f ∧ ∑ i ∈ s, g i = n := by
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [sum_empty] at hn
    exact ⟨f,le_rfl,by simp [Nat.eq_zero_of_le_zero hn]⟩
  | @insert i s hi ih =>
    rw [sum_insert hi] at hn
    obtain ⟨g,hg,he⟩ := ih (n-f i) (by omega)
    let u := fun j => if j=i then min n (f i) else g j
    refine ⟨u,?_,?_⟩
    · intro j
      by_cases h : j=i
      · simp [u,h]
      exact (if_neg h).le.trans (hg j)
    have h : ∑ j ∈ s, u j = ∑ j ∈ s,g j := by
      exact sum_congr rfl fun j hj => if_neg (by rintro rfl; contradiction)
    rw [sum_insert hi,h,he,show u i=min n (f i) by simp [u]]
    omega

end Integral
end Persist.Layers
