import NoethLower
import NoethUpper

/-! The least number of almost integral fractions needed for a
Noetherian extension is intrinsic to the underlying commutative ring. -/
noncomputable section
namespace Persist.Horizon.Audit.Cone
open scoped Classical
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000

theorem Frame.criterion {A : Type} [CommRing A] [IsDomain A] [Algebra ℝ A]
    {ι : Type} [Fintype ι] {a r : ℕ} (p : Frame A ι a) :
    Cleared A r ↔ a ≤ r :=
  ⟨p.necessary,p.enough⟩

theorem Frame.minimum {A : Type} [CommRing A] [IsDomain A] [Algebra ℝ A]
    {ι : Type} [Fintype ι] {a : ℕ} (p : Frame A ι a) :
    IsLeast {r : ℕ | Cleared A r} a :=
  ⟨p.enough le_rfl,fun _ hr => p.necessary hr⟩

end Persist.Horizon.Audit.Cone
