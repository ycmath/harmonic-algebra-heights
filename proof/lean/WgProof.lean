import WgFamily

noncomputable section
namespace Persist.Horizon.Reader
open GeoJoin Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 220000

/-- Both the geometric invariant and the normalized fraction are
tracked on the same body throughout the induction. -/
structure Certified (P : Body) (d a : ℕ) : Prop where
  real : Realizes P d a
  fraction : Expansion P d a

variable {P Q : Body} {d e a b : ℕ}

theorem Certified.point : Certified GeoJoin.pure 0 0 :=
  ⟨Joint.Trade.point_core.realizes,Reader.point⟩

theorem Certified.seed [sc : Scale] (t : Data) (s : Bool) :
    Certified (body t s) (4+t.k+t.l) (if s then 1 else 0) :=
  ⟨Match.legal t s,Reader.seed t s⟩

theorem Certified.insert (p : Certified P d a) (q : Certified Q e b) (v : P.V) :
    Certified (Vertex.S P Q v) (d+e) (a+b) :=
  ⟨Twelve.Join.joined v p.real q.real,
   p.fraction.insert q.fraction v (Joint.Trade.Threshold.from_realizes q.real)⟩

theorem Certified.double (p : Certified P d a) (q : Certified Q e b) :
    Certified (D P Q) (d+e+1) (a+b) := by
  have hp := Joint.Trade.Threshold.from_realizes p.real
  have hq := Joint.Trade.Threshold.from_realizes q.real
  have h := ((Joint.Trade.core_of p.real hp).join (Joint.Trade.core_of q.real hq)).realizes
  rw [show d+1+(e+1)-1=d+e+1 by omega] at h
  exact ⟨h,p.fraction.double q.fraction hp hq⟩

theorem Certified.segment : Certified (D GeoJoin.pure GeoJoin.pure) 1 0 :=
  Certified.point.double Certified.point

theorem expansion_segment : Expansion (D GeoJoin.pure GeoJoin.pure) 1 0 :=
  Certified.segment.fraction

theorem Certified.actual_dimension (p : Certified P d a) : Certified P (dim P) a := by
  rwa [p.real.2.2.1]

theorem Family.certified (p : Family P) : ∃ a, Certified P (dim P) a := by
  induction p with
  | point => exact ⟨_,Certified.point.actual_dimension⟩
  | seed t s => exact ⟨_,(Certified.seed t s).actual_dimension⟩
  | insert v _ _ hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨_,(ha.insert hb v).actual_dimension⟩
  | double _ _ hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨_,(ha.double hb).actual_dimension⟩

theorem Family.at_dim (p : Family P) (hd : dim P=d) : ∃ a, Certified P d a :=
  hd ▸ p.certified

theorem Family.recover (p : Family P) (q : Family Q)
    (hp : dim P=d) (hq : dim Q=d) {x : ℤ} (hx : 1<x)
    (h : ∀ i, i ≤ 2*d → sample P x i = sample Q x i) :
    ∃ a, Realizes P d a ∧ Realizes Q d a := by
  obtain ⟨a,ha⟩ := p.at_dim hp
  obtain ⟨b,hb⟩ := q.at_dim hq
  obtain rfl : a=b := ha.fraction.recover hb.fraction hx h
  exact ⟨a,ha.real,hb.real⟩

end Persist.Horizon.Reader
