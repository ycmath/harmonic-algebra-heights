import StFacesBase

/-! Strictly positive barycentric representations persist on the
old section, including through all earlier attachments. -/
noncomputable section
namespace Persist.Extension
open GeoJoin Finset
open scoped Classical
set_option maxHeartbeats 1800000
variable {P : Body} {m r : ℕ} {x z : Pt P}

theorem Center.inside (hx : Center P m x) : GeoJoin.inside P m x := by
  obtain ⟨c,hc,hf,he⟩ := hx
  exact ⟨c,fun i => (hc i).le,hf,he⟩

end Persist.Extension
