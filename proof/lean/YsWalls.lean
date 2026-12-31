import YaTrade
import ZhHStar
import ZjWalls

/-! Integral facets after inserting one centred simplex at a vertex of
    another. The first coordinates remain in their original lattice. -/
noncomputable section
namespace Persist.Twelve.Join
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 220000

variable {P Q : Body}

def leftWall (P Q : Body) (v : P.V) (f : Pt P →+ ℤ) :
    Pt (Vertex.S P Q v) →+ ℤ where
  toFun x := f (Vertex.fst P Q v x)
  map_zero' := f.map_zero
  map_add' x y := f.map_add (Vertex.fst P Q v x) (Vertex.fst P Q v y)

def acrossWall (P Q : Body) (v : P.V) (f : Pt P →+ ℤ) (g : Pt Q →+ ℤ) :
    Pt (Vertex.S P Q v) →+ ℤ where
  toFun x := f (Vertex.fst P Q v x) + (1-f (P.mat v)) * g (Vertex.snd P Q v x)
  map_zero' := by
    rw [show Vertex.fst P Q v 0=0 from rfl,show Vertex.snd P Q v 0=0 from rfl,
      map_zero,map_zero,mul_zero,zero_add]
  map_add' x y := by
    rw [show Vertex.fst P Q v (x+y) = Vertex.fst P Q v x + Vertex.fst P Q v y from rfl,
      show Vertex.snd P Q v (x+y) = Vertex.snd P Q v x + Vertex.snd P Q v y from rfl,
      map_add,map_add]
    ring

theorem walls (v : P.V) (p : UnitWalls P) (q : UnitWalls Q) :
    UnitWalls (Vertex.S P Q v) := by
  rintro (i|j)
  · obtain ⟨f,hf,he⟩ := p i.val
    refine ⟨leftWall P Q v f,hf,?_⟩
    rintro (a|b) hn
    · exact he a.val (fun e => hn (congrArg Sum.inl (Subtype.ext e)))
    exact he v (Ne.symm i.property)
  obtain ⟨f,hf,he⟩ := p v
  obtain ⟨g,hg,ht⟩ := q j
  refine ⟨acrossWall P Q v f g,?_,?_⟩
  · change f (P.mat v)+(1-f (P.mat v))*g (Q.mat j) < 1
    have h := mul_lt_mul_of_pos_left hg (sub_pos.mpr hf)
    linarith
  rintro (a|b) hn
  · change f (P.mat a.val)+(1-f (P.mat v))*g 0=1
    rw [he _ a.property,map_zero,mul_zero,add_zero]
  change f (P.mat v)+(1-f (P.mat v))*g (Q.mat b)=1
  rw [ht b (fun e => hn (congrArg Sum.inr e)),mul_one]
  omega

variable {d e a b : ℕ}

theorem joined (v : P.V) (p : Realizes P d a) (q : Realizes Q e b) :
    Realizes (Vertex.S P Q v) (d+e) (a+b) := by
  have z := Joint.Trade.Threshold.from_realizes q
  have h₀ := p.2.2.2.2.1
  have h₁ : ∃ x, Extension.Center P 1 x := ⟨0,(h₀ 0).mpr rfl⟩
  have hr := Vertex.no_join v z h₁
  refine ⟨Vertex.simple v p.1 z,Vertex.idp_S v z p.2.1,
    by rw [Vertex.dim_S v p.1 z,p.2.2.1,q.2.2.1],
    walls v p.2.2.2.1 q.2.2.2.1,?_,hr.1,hr.2,
    Vertex.exhibits v p.1 z p.2.2.2.2.2.2.2 q.2.2.2.2.2.2.2⟩
  intro x
  rw [Vertex.unit_iff v z,h₀]
  constructor
  · rintro ⟨h,k⟩
    funext i
    rcases i with i|i
    · exact congrFun h i
    exact congrFun k i
  rintro rfl
  exact ⟨rfl,rfl⟩

theorem padded (p : Realizes P d a) : Realizes (D P GeoJoin.pure) (d+1) a := by
  have h := Joint.Trade.core_of p (Joint.Trade.Threshold.from_realizes p)
  simpa using (h.join Joint.Trade.point_core).realizes

end Persist.Twelve.Join
