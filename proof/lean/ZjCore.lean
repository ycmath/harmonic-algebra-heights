import ZhCost

/-! Keep the pointwise real threshold property alongside the usual
    reflexive conclusion, so that each successor is a genuine D-join. -/
noncomputable section
namespace Persist.Joint.Trade
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

structure Core (P : Body) (m a : ℕ) : Prop where
  grid : Quant P
  walls : UnitWalls P
  dim_eq : dim P+1=m
  price : Price P a

variable {P Q R S : Body} {m u a b d : ℕ}

theorem Core.realizes (p : Core P m a) : Realizes P (m-1) a := by
  have hu := UnitGap.Geometry.interior_nocut (P:=P) (p:=0)
    ((p.grid.unique_interior 0).mpr rfl)
  exact ⟨p.grid.simple,p.grid.idp,by have := p.dim_eq;omega,p.walls,
    p.grid.unique_interior,hu,hu.noJoin,p.price.both p.grid⟩

theorem core_of (p : Realizes P d a) (h : Quant P) : Core P (d+1) a := by
  obtain ⟨_,_,hd,hw,_,_,_,h₀,_,he,_⟩ := p
  exact ⟨h,hw,by rw [hd],h₀,he⟩

theorem Core.join (p : Core P m a) (q : Core Q u b) :
    Core (D P Q) (m+u) (a+b) :=
  ⟨quant p.grid q.grid,p.walls.join q.walls,
    by rw [dim_D p.grid.simple q.grid.simple];have := p.dim_eq;have := q.dim_eq;omega,
    p.price.join q.price p.grid q.grid⟩

theorem point_core : Core GeoJoin.pure 1 0 :=
  ⟨pointBook.grid,pointBook.faces,pointBook.size,pointBook.fee⟩

end Persist.Joint.Trade
