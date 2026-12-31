import AtlasBasic

/-! Transport along a vertex insertion. Support is checked on the
actual spanning packets, not just on their Hilbert series. -/
noncomputable section
namespace Persist.Horizon.Audit.Cone.Atlas
open GeoJoin Harmonic MvPolynomial CentralJoin
open scoped Classical
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000
variable {P Q : Body} {a b : ℕ}

def vertex (p : Chart P a) (q : Chart Q b) (v : P.V) (hq : Quant Q) :
    Chart (Vertex.S P Q v) (a+b) where
  e := Sum.elim p.e q.e
  J := p.J.disjSum q.J
  pos := by
    rintro (i|i)
    · exact p.pos i
    exact q.pos i
  count := by rw [Finset.card_disjSum,p.count,q.count]
  fit := by
    intro n j f hf
    rw [Vertex.packet_span v hq] at hf
    refine fits_span ?_ hf
    rintro _ ⟨r,s,i,k,rfl,_,F,hF,G,hG,rfl⟩
    apply fits_product (n:=r) (m:=s)
    · exact fits_rename (Vertex.inclP P Q v) (fun _ => rfl)
        (fun _ => Finset.inl_mem_disjSum.mp) (p.fit r i F hF)
    exact fits_rename (Vertex.inclQ P Q v) (fun _ => rfl)
      (fun _ => Finset.inr_mem_disjSum.mp) (q.fit s k G hG)
  present := by
    rintro (i|i) hi
    · have h := Vertex.liftP_mem v hq
        (p.present i (fun hh => hi (Finset.inl_mem_disjSum.mpr hh)))
      rw [Vertex.liftP,map_pow,rename_X] at h
      exact h
    have h := Vertex.liftQ_mem v hq
      (q.present i (fun hh => hi (Finset.inr_mem_disjSum.mpr hh)))
    rw [Vertex.liftQ,map_pow,rename_X] at h
    exact h
  shifts := by
    rintro (i|i) hi m
    · have h := Vertex.liftP_mem v hq (p.shifts i (Finset.inl_mem_disjSum.mp hi) m)
      rw [Vertex.liftP,map_pow,rename_X] at h
      exact h
    have h := Vertex.liftQ_mem v hq (q.shifts i (Finset.inr_mem_disjSum.mp hi) m)
    rw [Vertex.liftQ,map_pow,rename_X] at h
    exact h

end Persist.Horizon.Audit.Cone.Atlas
