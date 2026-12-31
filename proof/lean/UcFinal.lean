import UbRaw
import UcGather

/-! Exact integer realizations in the displayed coordinates, with
one interior lattice point and the same wall conditions at every height. -/
noncomputable section
namespace Persist.Horizon.Geometry
open GeoJoin Finset CentralJoin Atoms
open scoped Classical
variable [sc : Scale]
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000
variable (t : Data) (s : Bool)

lemma split_point (n : ℕ) (x y z u : ℤ) (v : Lane t → ℤ) (h : Slots t → ℤ)
    (hf : fits t s n x y z u v h) :
    Extension.Splits (body t s) n (pack x y z u v h - n • centre t s) := by
  obtain ⟨he,hc⟩ := gather t s n x y z u v h hf
  obtain ⟨f,hf,hg⟩ := Pack.passes (price t s) (price_good t s)
    (Atoms.collect t s x y z u v h) n hc
  refine ⟨fun i => item t s (f i) - centre t s,fun i => item_mem t s _ (hg i),?_⟩
  rw [sum_sub_distrib,item_sum,hf,he,sum_const,card_univ,Fintype.card_fin]

lemma all_covered (n : ℕ) (p : Pt (body t s)) :
    ∃ (x y z u : ℤ) (v : Lane t → ℤ) (h : Slots t → ℤ),
      pack x y z u v h - n • centre t s = p := by
  let r : Ax t → ℤ := p + n • centre t s
  have e : pack (r ix) (r iy) (r iz) (r iu) (lanes t r) (slots t r) = r := by
    funext i
    rcases i with _|(_|(_|(_|i|j))) <;> rfl
  exact ⟨r ix,r iy,r iz,r iu,lanes t r,slots t r,by rw [e];exact add_sub_cancel_right _ _⟩

theorem idp_body (t : Data) (s : Bool) : GeoJoin.idp (body t s) := by
  intro n p
  constructor
  · obtain ⟨x,y,z,u,v,h,rfl⟩ := all_covered t s n p
    exact fun hp => split_point t s n x y z u v h ((geometry t s n x y z u v h).mp hp)
  exact fun ⟨_,hw,he⟩ => he ▸ inside_sum hw

theorem quant (t : Data) (s : Bool) : CentralJoin.Quant (body t s) :=
  (frame t s).quant (idp_body t s)

theorem realization (t : Data) (s : Bool) :
    Simple (body t s) ∧ GeoJoin.idp (body t s) ∧ dim (body t s)=4+t.k+t.l ∧
    UnitWalls (body t s) ∧ (∀ x,Extension.Center (body t s) 1 x ↔ x=0) ∧
    Growth.Parity.NoFreeJoin (body t s) := by
  have hx := (quant t s).unique_interior
  have hu := UnitGap.Geometry.interior_nocut (P:=body t s) (p:=0) ((hx 0).mpr rfl)
  exact ⟨simple t s,idp_body t s,dimension t s,walls t s,hx,hu.noJoin⟩

end Persist.Horizon.Geometry
