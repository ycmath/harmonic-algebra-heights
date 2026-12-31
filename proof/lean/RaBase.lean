import JnReciprocityBase
import StFacesCenter

/- The positive-height relative interior is expressed by all positive
   weights on the specified spanning vertices. Use the actual real rank. -/
noncomputable section
namespace Persist.Growth
open GeoJoin Reeve

def sites (s : Bool) (P : Body) (n : ℕ) : Pt P → Prop :=
  if s then Extension.Center P n else inside P n

def SceneSeries (s : Bool) (P : Body) (F : GradedSeries) : Prop :=
  ∀ n j, (PowerSeries.coeff n F).coeff j = (rankJump P (sites s P n) j : ℤ)

theorem actual (P : Body) : SceneSeries false P (grades P) := actual_grades P
end Persist.Growth
