import AtlasDouble
import AtlasSeed
import AtlasVertex

/-! Joint induction on the actual family. The membership certificate
and the support chart are built at the same obstruction amount. Its
uniqueness identifies that amount with the supplied geometric witness. -/
noncomputable section
namespace Persist.Horizon.Audit.Cone
open GeoJoin CentralJoin Growth
open scoped Classical
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000

theorem Atlas.certified {P : Body} (p : Reader.Family P) :
    ∃ d a : ℕ, Reader.Certified P d a ∧ Nonempty (Chart P a) := by
  induction p with
  | point => exact ⟨0,0,Reader.Certified.point,⟨Atlas.point⟩⟩
  | seed t s => exact ⟨_,_,Reader.Certified.seed t s,⟨Atlas.seed t s⟩⟩
  | insert v _ _ ih jh =>
    obtain ⟨d,a,hp,⟨p⟩⟩ := ih
    obtain ⟨e,b,hq,⟨q⟩⟩ := jh
    exact ⟨d+e,a+b,hp.insert hq v,
      ⟨Atlas.vertex p q v (Joint.Trade.Threshold.from_realizes hq.real)⟩⟩
  | double _ _ ih jh =>
    obtain ⟨d,a,hp,⟨p⟩⟩ := ih
    obtain ⟨e,b,hq,⟨q⟩⟩ := jh
    exact ⟨d+e+1,a+b,hp.double hq,
      ⟨Atlas.double p q (Joint.Trade.Threshold.from_realizes hp.real)
        (Joint.Trade.Threshold.from_realizes hq.real)⟩⟩

/-- An honest support chart for all harmonic components of the specified
body, with precisely its intrinsic obstruction number of exceptional axes. -/
theorem atlas {P : Body} {d a : ℕ} (p : Reader.Family P)
    (h : CentralJoin.Realizes P d a) : Nonempty (Chart P a) := by
  obtain ⟨_,b,w,hb⟩ := Atlas.certified p
  have e : b=a :=
    (Exhibits.unique w.real.2.2.2.2.2.2.2 h.2.2.2.2.2.2.2).1
  exact e ▸ hb

end Persist.Horizon.Audit.Cone
