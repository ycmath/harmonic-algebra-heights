import RaReciprocity
import RsRegular

/- The open series of the point begins in height one. -/
noncomputable section
namespace Persist.Growth
open GeoJoin Polynomial
open Reeve (GradedSeries BiPoly)
open scoped Classical
set_option maxHeartbeats 2500000

namespace ReciprocalJoin
variable {P Q : Body} {s : Bool}

theorem point_shift :
    series true GeoJoin.pure = PowerSeries.X * series false GeoJoin.pure := by
  haveI := valid_ne valid_pure
  ext n k
  cases n with
  | zero => rw [open_zero,PowerSeries.coeff_zero_X_mul]
  | succ n =>
    have he : sites true GeoJoin.pure (n+1) = sites false GeoJoin.pure n := by
      funext x
      apply propext
      constructor
      · intro _
        refine ⟨fun _ => n,fun _ => Nat.cast_nonneg _,by simp [GeoJoin.pure],?_⟩
        intro j
        cases j
      intro _
      refine ⟨fun _ => ((n+1:ℕ):ℝ),fun _ => by positivity,by simp [GeoJoin.pure],?_⟩
      intro j
      cases j
    rw [PowerSeries.coeff_succ_X_mul,model,model,he]

end ReciprocalJoin

end Persist.Growth
