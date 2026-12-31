import UrFinal
import UwExtend

noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open PowerSeries

open Range
theorem prescribe {h : ℕ} (hh : 1≤h) {f : Pol} (hf : f∈window h h) :
    ∃ t∈stage h h, t.1=1 ∧ t.2.1=0 ∧ silent h t ∧
      cf (h+1) t.2.2 = ((h+1:ℕ):Pol)*f := by
  obtain ⟨x,xh,xm,xt,xs⟩ := through h h le_rfl
  obtain ⟨y,yh,ym,yt,ys,ye⟩ := hf
  refine ⟨x+y,(stage h h).add_mem xh yh,?_,?_,?_,?_⟩
  · change x.1+y.1=1
    rw [xm,ym,add_zero]
  · change x.2.1+y.2.1=0
    rw [xt,yt.2 hh,add_zero]
  · exact silent.add (t:=x) (fun i hi hu => xs i hi (by omega)) ys
  change cf (h+1) (x.2.2+y.2.2)=_
  rw [map_add,xs _ (by omega) le_rfl,ye,zero_add]

theorem adjacent (h j : ℕ) (hh : 1≤h) (hj : band h h j) :
    Conclusion h j := by
  have e : target h h j := by rw [target,if_neg (by omega)]; exact hj
  obtain ⟨_,ht,hw,hg,hs,he⟩ := prescribe hh (unit_move le_rfl e)
  exact conclude hh ht hw hg hs he

theorem horizon (h : ℕ) (hh : 1≤h) : Conclusion h (cap h) :=
  adjacent h (cap h) hh (band_cap h h hh)

end Persist.Horizon.Book
