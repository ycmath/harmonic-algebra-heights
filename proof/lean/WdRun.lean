import WdStep

noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin PowerSeries
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000

open Range
variable [ρ : Stretch]

theorem adjust {h m k : ℕ} {p : PS} {t : Trace}
    (g : RoomFor h m) (hp : Conforming h p) (hc : Covered h m p)
    (ht : t∈stage h (k-1)) (hs : agrees k t (targetSeries m p))
    (hg : t.2.1=0) (hk : 1≤k) (hz : k+1≤h) :
    ∃ y∈stage h k, y.1 = t.1 ∧ y.2.1=0 ∧ agrees (k+1) y (targetSeries m p) := by
  obtain ⟨f,he,hf⟩ := residual g hp hc hz ht hs
  have kb : k≤h := by omega
  obtain ⟨x,hx,xm,xb,xs,xe⟩ := allowed_mem hk kb hf
  refine ⟨t-x,(stage h k).sub_mem (expand_stage h k hk kb ht) hx,?_,?_,?_⟩
  · change t.1-x.1=t.1
    rw [xm,sub_zero]
  · change t.2.1-x.2.1=0
    rw [hg,xb.2 hk,sub_zero]
  intro i hi hu
  change cf i (t.2.2-x.2.2)=_
  rw [map_sub]
  by_cases lt : i≤k
  · rw [xs _ hi lt,sub_zero,hs _ hi lt]
  rw [show i=k+1 by omega,xe,←he]
  abel

theorem prescribe_all {h m : ℕ} (g : RoomFor h m) (z : ℤ) (p : PS)
    (hp : Conforming h p) (hc : Covered h m p)
    (k : ℕ) (hk : k+1 ≤ h) :
    ∃ t∈stage h k, t.1=z ∧ t.2.1=0 ∧ agrees (k+1) t (targetSeries m p) := by
  induction k with
  | zero =>
    obtain ⟨x,hx,xm,xt,xs⟩ := first_rows h
    refine ⟨z • x,(stage h 0).smul_mem z hx,?_,?_,?_⟩
    · change z • x.1=z
      rw [xm,zsmul_eq_mul,Int.cast_id,mul_one]
    · change z • x.2.1=0
      rw [xt,smul_zero]
    intro i hi hu
    have hn : i=1 := by omega
    rw [(xs.smul z) i hi hu,hn,target_first hp]
  | succ k ih =>
    obtain ⟨x,hx,xm,xt,xs⟩ := ih (by omega)
    obtain ⟨y,hy,ym,yt,ys⟩ := adjust g hp hc (k:=k+1) hx xs xt (by omega) hk
    exact ⟨y,hy,ym.trans xm,yt,ys⟩

end Persist.Horizon.Book
