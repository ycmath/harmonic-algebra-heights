import GradedCore
import RaSupply
import RjReciprocal
import RfGeneration
import RuFresh

/-! With one tip there are no front variables. At height one and
grade b, the horizontal exponent runs through 0,...,k-1 and k+1.
There are no products of two positive-height pieces. -/
noncomputable section
namespace Persist.Harmonic
open Layers Finset


open scoped Classical
set_option maxHeartbeats 1900000

namespace OneTip


end OneTip

theorem one_products_empty (P : GeoJoin.Body) (j : ℕ) : productsAt P 1 j = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨n,m,_,_,hn,hm,he,_⟩
  omega

end Persist.Harmonic
