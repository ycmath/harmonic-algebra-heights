import WdCommon
import WiProgram

/-! The fixed-scale example can also be kept inside the same class.
It uses the capacity of the stated horizon, without enlarging the scale
to meet a general prescription threshold. -/
noncomputable section
namespace Persist.Horizon.Book.Paired
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

def Response (C : Property) (h : ℕ) (f : Pol) : Prop :=
  ∃ (P Q : Body) (d a : ℕ), C P d (a+1) ∧ C Q d a ∧ Realizes P d (a+1) ∧
    Realizes Q d a ∧ Seen h P Q f ∧ 0 < a

def ConclusionIn (C : Property) (h j : ℕ) : Prop :=
  ∃ (P Q : Body) (d a : ℕ), C P d (a+1) ∧ C Q d a ∧ Realizes P d (a+1) ∧
    Realizes Q d a ∧ Joint.Shared P Q ∧ Hidden.EqualTo P Q h ∧
    (∀ i r, 0 < i → i ≤ h → Module.finrank ℝ (old P i r)=Module.finrank ℝ (old Q i r)) ∧
    row P (h+1)-row Q (h+1) = move j ∧
    (∀ r, (Module.finrank ℝ (old P (h+1) r) : ℤ) - Module.finrank ℝ (old Q (h+1) r) =
      (if r=j+2 then (1:ℤ) else 0) - (if r=j+1 then (1:ℤ) else 0)) ∧ 0 < a

theorem Response.adjacent {C : Property} {h j : ℕ} (g : Response C h (move j)) :
    ConclusionIn C h j := by
  obtain ⟨P,Q,d,a,u,v,p,r,e,k⟩ := g
  exact ⟨P,Q,d,a,u,v,p,r,e.observed,e.closed,e.old_ranks,e.next_row,
    fun i => (e.next_old i).trans (step_coeff j i),k⟩

/-- Preserve membership when a common positive block is added. -/
theorem response (C : Property) [Closed C] {h : ℕ} (hh : 1 ≤ h)
    {f : Pol} (hf : f ∈ window h h) : Response C h f := by
  obtain ⟨t,ht,hw,hg,hs,he⟩ := prescribe hh hf
  obtain ⟨P,Q,d,a,b,hp,hq,ho,hw',hj,htail⟩ := actual C ht
  have hr := rows_silent hj hs
  have hshare := shared_rows hp.real hq.real ho (hr 1 hh) htail hg
  have hrel : Relative h P Q f := by
    refine ⟨ho,hshare.2.2.2.2,?_,?_⟩
    · rw [hj]
      exact hs
    rwa [hj]
  let v : P.V := hp.real.1.ne.some
  let w : Q.V := hq.real.1.ne.some
  have hi := Joint.Trade.Threshold.from_realizes hp.real
  have e : a+a=b+a+1 := by omega
  have k := hp.join hp v
  rw [e] at k
  have j := hq.join hp w
  have hx := hrel.sum (Relative.refl h P) v w hi hi
  rw [add_zero] at hx
  exact ⟨_,_,_,_,k.prop,j.prop,k.real,j.real,hx.seen k.real j.real,by omega⟩

theorem adjacent (C : Property) [Closed C] (h j : ℕ) (hh : 1 ≤ h)
    (hj : Range.band h h j) : ConclusionIn C h j := by
  have he : target h h j := by rw [target,if_neg (by omega)]; exact hj
  exact (response C hh (unit_move le_rfl he)).adjacent

theorem horizon (C : Property) [Closed C] (h : ℕ) (hh : 1 ≤ h) :
    ConclusionIn C h (Range.cap h) :=
  adjacent C h (Range.cap h) hh (Range.band_cap h h hh)

end Persist.Horizon.Book.Paired
