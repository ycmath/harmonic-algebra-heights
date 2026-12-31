import UrPaid
import UwSeed

noncomputable section
namespace Persist.Horizon.Book
variable [zoom : Range.Stretch]
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open PowerSeries

open Range
def lower (h k : ℕ) := cap h / (3*A h (k-1))
def upper (h k : ℕ) := (k+1)*cap h + ((k+1)*cap h)/B h (k-1)

def Allowed (h k : ℕ) (f : Pol) :=
  f.eval 1=0 ∧ ∀ j, j≤lower h k ∨ upper h k+2<j → f.coeff j=0

lemma allowed_mem {h k : ℕ} (hp : 0<k) (hk : k≤h) {f : Pol} (hf : Allowed h k f) :
    f ∈ window h k := by
  apply span_moves _ _ _ _ _ hf.1 hf.2
  intro j hl hu
  apply unit_move hk
  rw [target,if_neg hp.ne',band,if_neg hp.ne']
  exact ⟨hl,hu⟩

lemma paid_allowed {h k : ℕ} {t : Trace} (ht : t ∈ stage h (k-1))
    (hs : silent k t) : ∃ f : Pol, cf (k+1) t.2.2=((k+1:ℕ):Pol)*f ∧ Allowed h k f := by
  obtain ⟨f,hf⟩ := paid ht hs
  have hm : 6 ≤ 3*A h (k-1) := by have := A_big h (k-1);omega
  have hn : 1 ≤ k+1 := by omega
  have hne : ((k+1:ℕ):ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero _)
  refine ⟨f,hf,?_,?_⟩
  · have h₀ := cells_vanishes ht (k+1)
    rw [hf,Polynomial.eval_mul,Polynomial.eval_natCast] at h₀
    exact (mul_eq_zero.mp h₀).resolve_left hne
  intro j hj
  have e : (cf (k+1) t.2.2).coeff j=0 := by
    rcases hj with hl|hu
    · exact cells_bottom (cap_pos h) hm (B_pos _ _) ht hn hl
    apply cells_top (cap_pos h) hm (B_pos _ _) ht hn
    exact lt_trans (by exact Nat.lt_add_of_pos_right (by decide : 0<2)) hu
  rw [hf,Polynomial.coeff_natCast_mul] at e
  exact (mul_eq_zero.mp e).resolve_left hne

theorem next_silent {h k : ℕ} (hp : 0<k) (hk : k≤h) {t : Trace}
    (ht : t ∈ stage h (k-1)) (hw : t.1=1) (hg : t.2.1=0) (hs : silent k t) :
    ∃ u ∈ stage h k, u.1=1 ∧ u.2.1=0 ∧ silent (k+1) u := by
  obtain ⟨f,hf,hg'⟩ := paid_allowed ht hs
  obtain ⟨v,hv,vm,vb,vs,ve⟩ := allowed_mem hp hk hg'
  refine ⟨t-v,(stage h k).sub_mem (expand_stage _ _ hp hk ht) hv,?_,?_,?_⟩
  · change t.1-v.1=1
    rw [hw,vm,sub_zero]
  · change t.2.1-v.2.1=0
    rw [hg,vb.2 hp,sub_zero]
  intro j hj hn
  change cf j (t.2.2-v.2.2)=0
  rw [map_sub]
  by_cases e : j≤k
  · rw [hs _ hj e,vs _ hj e,sub_zero]
  rw [show j=k+1 by omega,hf,ve,sub_self]

theorem through (h k : ℕ) (hk : k≤h) :
    ∃ t ∈ stage h k, t.1=1 ∧ t.2.1=0 ∧ silent (k+1) t := by
  induction k with
  | zero => exact first_rows h
  | succ k ih =>
    obtain ⟨t,ht,hm,hg,hs⟩ := ih (Nat.le_of_succ_le hk)
    exact next_silent (Nat.succ_pos k) hk ht hm hg hs

end Persist.Horizon.Book
