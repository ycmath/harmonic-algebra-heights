import H0Base

/-! A unit interior point rules out every nonconstant binary height law.
    The two straight apex heights also rule out a common dilation. -/
noncomputable section
namespace Persist.UnitGap
open GeoJoin Finset Growth Extension Growth.Parity
open scoped Classical
set_option maxHeartbeats 1800000

namespace Geometry

theorem interior_nocut {P : Body} {p : Pt P} (h : Center P 1 p) :
    Unsplittable P := by
  obtain ⟨w,hpos,hs,he⟩ := h
  rw [Nat.cast_one] at hs
  intro f hf hb x y hx hy
  have hp := hf p w ⟨fun i => (hpos i).le,hs,he⟩
  have hlo (i : P.V) : 0 ≤ w i*(f (P.mat i):ℝ) := by
    rcases hb i with hi|hi <;> simp [hi,(hpos i).le]
  have hhi (i : P.V) : w i*(f (P.mat i):ℝ) ≤ w i := by
    rcases hb i with hi|hi <;> simp [hi,(hpos i).le]
  have uniform (i : P.V) : f (P.mat i)=f p := by
    rcases hb i with hi|hi
    · have lt : (f p:ℝ)<1 := hp.trans_lt (by
        refine lt_of_lt_of_eq (sum_lt_sum (fun i _ => hhi i) ⟨i,mem_univ _,?_⟩) hs
        simpa [hi] using hpos i)
      have ge : (0:ℝ) ≤ f p := by rw [hp];exact sum_nonneg fun j _ => hlo j
      have : f p<1 := by exact_mod_cast lt
      have : 0≤f p := by exact_mod_cast ge
      omega
    have lt : (0:ℝ)<f p := by
      rw [hp]
      exact sum_pos' (fun i _ => hlo i) ⟨i,mem_univ _,by simpa [hi] using hpos i⟩
    have ge : (f p:ℝ)≤1 := hp.trans_le ((sum_le_sum (fun i _ => hhi i)).trans_eq hs)
    have : 0<f p := by exact_mod_cast lt
    have : f p≤1 := by exact_mod_cast ge
    omega
  have constant (z : Pt P) (hz : inside P 1 z) : f z=f p := by
    obtain ⟨c,hc,ht,hd⟩ := hz
    rw [Nat.cast_one] at ht
    have h := hf z c ⟨hc,ht,hd⟩
    simp_rw [uniform] at h
    rw [←sum_mul,ht,one_mul] at h
    exact Int.cast_injective h
  exact (constant x hx).trans (constant y hy).symm

end Geometry
end Persist.UnitGap
