import PersTriangleSeries
import StIntrinsic
import StRefute

/-! A finite list of primitive demands is realized by *one* lattice
simplex. No integer decomposition hypothesis is imposed on that simplex. -/
noncomputable section
namespace Persist
open GeoJoin Reeve Polynomial
open scoped Classical
set_option maxHeartbeats 1600000

structure Simple (P : Body) : Prop where
  ne : Nonempty P.V
  ind : AffineIndependent ℝ (node P)
  card : Fintype.card P.V = Fintype.card P.A + 1

theorem Simple.full {P : Body} (hp : Simple P) :
    affineSpan ℝ (Set.range (node P)) = ⊤ := by
  rw [hp.ind.affineSpan_eq_top_iff_card_eq_finrank_add_one,Module.finrank_pi]
  exact hp.card

theorem Simple.point : Simple GeoJoin.pure :=
  ⟨valid_ne valid_pure,valid_pure.ind,valid_pure.count⟩

namespace RayData

end RayData

end Persist
