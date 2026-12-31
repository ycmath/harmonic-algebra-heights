import RaReciprocity
import RsReflect

/- Uniqueness of the two degrees for the same body. -/
noncomputable section
namespace Persist.Growth
open GeoJoin Reeve Polynomial
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

def Exhibits (P : Body) (x y : ℕ) : Prop :=
  ∃ (h : RationalAt false P) (k : RationalAt true P),
     amount false P h = x ∧ amount true P k = y

theorem Exhibits.unique {P : Body} {x y u v : ℕ}
    (h : Exhibits P x y) (g : Exhibits P u v) : x=u ∧ y=v := by
  obtain ⟨a,b,h1,h2⟩ := h
  obtain ⟨_,_,g1,g2⟩ := g
  exact ⟨Int.ofNat_inj.mp (h1.symm.trans g1),Int.ofNat_inj.mp (h2.symm.trans g2)⟩

end Persist.Growth
