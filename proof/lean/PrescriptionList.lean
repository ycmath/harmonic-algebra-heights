import Literal
import Realization

/-! The shift is chosen before the list. The responses preserve all
quotient dimensions and use one common reference at each large dimension.
The two extrema below are computed in the actual ungraded rings. -/
noncomputable section
namespace Persist.Horizon.Audit
open GeoJoin CentralJoin Reader Book Harmonic Cone Cone.Boundary
open RefereeAudit
open scoped Classical ENat
set_option maxHeartbeats 2100000

def Intrinsic (P : Body) (d a : ℕ) : Prop :=
  PaperBody P d a ∧
  IsGreatest (principalHeights (algebra P)) (↑a+1) ∧
  IsLeast {k | Cleared (algebra P) k} a

theorem certify_intrinsic {P : Body} {d a : ℕ} (h : Observed P d a) :
    Intrinsic P d a := ⟨unpack h.family h.body,h.height,h.minimum⟩

theorem prescribe_list (n : ℕ) (hn : 1 ≤ n) :
    ∀ m ≥ 6 * (48 * (n+2)) ^ (4*n+9), ∀ us : List Request,
    (∀ u ∈ us, conditions n u) ↔
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ (Q : Body) (b : ℕ), Intrinsic Q d b ∧ 0 < b ∧
      ∀ u ∈ us, ∃ (P : Body) (a : ℕ), Intrinsic P d a ∧ 0 < a ∧
        (a:ℤ)-b = u.1 ∧ ((a:ℤ)+1)-(b+1) = u.1 ∧ data_equal P Q ∧
        quotient n m P Q u ∧ (u.1 ≠ 0 → ¬ Nonempty ((algebra P) ≃+* (algebra Q))) := by
  intro m hm us
  constructor
  · intro ok
    let s : Demands := (us.map liftReq).toFinset
    have hc : ∀ v ∈ s, Conforming n v.2 := by
      intro v hv
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      exact (exact_conditions n u).mpr (ok u hu)
    obtain ⟨d₀,hd⟩ := (Cone.prescription n hn m hm s).mp hc
    refine ⟨d₀,?_⟩
    intro d hd'
    obtain ⟨Q,b,q,hb,each⟩ := hd d hd'
    refine ⟨Q,b,certify_intrinsic q,hb,?_⟩
    intro u hu
    have hv : liftReq u ∈ s := List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,rfl⟩)
    obtain ⟨P,a,p,ha,dif,eq,hr,ne⟩ := each (liftReq u) hv
    change (a:ℤ)-b=u.1 at dif
    exact ⟨P,a,certify_intrinsic p,ha,dif,by omega,
      ⟨eq.1,eq.2.2.2.1,eq.2.2.2.2⟩,Amplify.checked_ratio.mp hr,ne⟩
  rintro ⟨d,k⟩ u hu
  obtain ⟨Q,b,rq,_,each⟩ := k d le_rfl
  obtain ⟨P,a,rp,_,_,_,eq,hr,_⟩ := each u hu
  obtain ⟨_,hp⟩ := ((same_family P).mp rp.1.family).at_dim rp.1.dimension
  obtain ⟨_,hq⟩ := ((same_family Q).mp rq.1.family).at_dim rq.1.dimension
  exact (exact_conditions n u).mp
    (force_zero hn (Joint.shared hp.real hq.real eq.1 eq.2.2) (Amplify.checked_ratio.mpr hr))

#print axioms prescribe_list
end Persist.Horizon.Audit
