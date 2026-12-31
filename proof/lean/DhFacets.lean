import DaGrades
import DbWalls

noncomputable section
namespace Persist.CentralJoin
open GeoJoin Harmonic Finset Growth
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 250000

/-- Facets opposite all the listed vertices have integral supporting forms
    at level one. For a full simplex containing the origin in its interior
    this is the facet formulation of reflexivity. -/
def UnitWalls (P : Body) : Prop :=
  ∀ i : P.V, ∃ f : Pt P →+ ℤ, f (P.mat i)<1 ∧ ∀ j, j≠i → f (P.mat j)=1

namespace Seed

end Seed
variable {P Q : Body}

def wallL (P Q : Body) (f : Pt P →+ ℤ) : Pt (D P Q) →+ ℤ where
  toFun z := 2*f (fst P Q z) - z none
  map_zero' := by rw [show fst P Q 0=0 from rfl,map_zero,Pi.zero_apply];ring
  map_add' x y := by
    rw [show fst P Q (x+y)=fst P Q x+fst P Q y from rfl,map_add,Pi.add_apply];ring

def wallR (P Q : Body) (f : Pt Q →+ ℤ) : Pt (D P Q) →+ ℤ where
  toFun z := 2*f (snd P Q z) + z none
  map_zero' := by rw [show snd P Q 0=0 from rfl,map_zero,Pi.zero_apply];ring
  map_add' x y := by
    rw [show snd P Q (x+y)=snd P Q x+snd P Q y from rfl,map_add,Pi.add_apply];ring

theorem UnitWalls.join (p : UnitWalls P) (q : UnitWalls Q) : UnitWalls (D P Q) := by
  rintro (v|w)
  · obtain ⟨f,hg,h⟩ := p v
    refine ⟨wallL P Q f,?_,?_⟩
    · change 2*f (P.mat v)-1 < 1;omega
    rintro (i|j) hn
    · change 2*f (P.mat i)-1 = 1
      rw [h i (fun e => hn (congrArg Sum.inl e))];norm_num
    change 2*f 0 - (-1)=1;rw [map_zero];norm_num
  obtain ⟨f,hg,h⟩ := q w
  refine ⟨wallR P Q f,?_,?_⟩
  · change 2*f (Q.mat w)+(-1)<1;omega
  rintro (i|j) hn
  · change 2*f 0 + 1=1;rw [map_zero];norm_num
  change 2*f (Q.mat j)+(-1)=1
  rw [h j (fun e => hn (congrArg Sum.inr e))];norm_num

theorem point_walls : UnitWalls GeoJoin.pure := by
  intro i
  haveI : Subsingleton GeoJoin.pure.V := inferInstanceAs (Subsingleton Unit)
  exact ⟨0,by simp,fun j h => (h (Subsingleton.elim _ _)).elim⟩

end Persist.CentralJoin
