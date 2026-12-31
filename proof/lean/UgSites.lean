import UgDraw

noncomputable section
namespace Persist.Horizon
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
variable [sc : Scale]
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000
namespace Nodes
open Stack MvPolynomial Geometry UnitGap.Stairs
variable {t : Data} {s : Bool} {n m j : ℕ}

theorem onto (t : Data) (s : Bool) (n : ℕ) (p : Pt (body t s))
    (hp : inside (body t s) n p) : ∃ v,draw t s n v=p := by
  let q := p + n • centre t s
  obtain ⟨x,y,z,u,v,h,he⟩ : ∃ x y z u v h, pack (t:=t) x y z u v h=q :=
    ⟨q ix,q iy,q iz,q iu,fun i => q (iv i),fun j => q (ih j),
      by funext j;rcases j with _|(_|(_|(_|i|j))) <;> rfl⟩
  have hq : pack (t:=t) x y z u v h-n • centre t s=p :=
    by rw [he];exact add_sub_cancel_right _ _
  have hc := (geometry t s n x y z u v h).mp (by rw [hq];exact hp)
  let i := atX s x.toNat
  have e : (atX s i:ℤ)=x := by rw [show atX s i=x.toNat from invol s _, Int.toNat_of_nonneg hc.1]
  obtain ⟨hu,hv,hh,hy,hz,_⟩ := (formula t s n i y z u v h).mp (by rw [e];exact hc)
  let vs (j : Lane t) := (v j).toNat
  let hs (j : Slots t) := (h j - (floorY t (t.p j) (vs (t.p j)):ℤ)).toNat
  have me : (fun j => (vs j:ℤ))=v := funext fun j => Int.toNat_of_nonneg (hv j)
  have mh : anchors t vs hs=h := by
    funext j
    have hl : (floorY t (t.p j) (vs (t.p j)):ℤ) ≤ h j := by
      rw [←floor_test,show (vs (t.p j):ℤ)=v (t.p j) from congrFun me _]
      exact hh j
    rw [anchors,show (hs j:ℤ)=h j-floorY t (t.p j) (vs (t.p j)) from
      Int.toNat_of_nonneg (sub_nonneg.mpr hl)]
    omega
  refine ⟨pack i (y-off s i).toNat (z-off s i).toNat u.toNat vs hs,?_⟩
  unfold draw
  rw [←hq]
  change pack (t:=t) (atX s i:ℤ) (off s i+(y-off s i).toNat)
     (off s i+(z-off s i).toNat) u.toNat (fun j => (vs j:ℤ)) (anchors t vs hs) - _=_
  rw [me,mh,e,Int.toNat_of_nonneg hu,Int.toNat_of_nonneg (sub_nonneg.mpr hy),
    Int.toNat_of_nonneg (sub_nonneg.mpr hz),add_sub_cancel,add_sub_cancel]

abbrev Mass (t : Data) (s : Bool) (n : ℕ) := {v : Label t // charge t s v ≤ L*n}
def equivSites (t : Data) (s : Bool) (n : ℕ) :
    Mass t s n ≃ Scene (body t s) n :=
  Equiv.ofBijective (fun v => ⟨draw t s n v.val,(allowed t s n _).mpr v.property⟩) (by
    constructor
    · exact fun _ _ h => Subtype.ext (draw_inj t s n (congrArg Subtype.val h))
    rintro ⟨p,hp⟩
    obtain ⟨v,rfl⟩ := onto t s n p hp
    exact ⟨⟨v,(allowed ..).mp hp⟩,rfl⟩)

def byGrade (t : Data) (s : Bool) (n j : ℕ) :
    Labels t s n j ≃ {v : Mass t s n // size v.val = j} where
  toFun v := ⟨⟨v.val,v.property.1⟩,v.property.2⟩
  invFun v := ⟨v.val.val,v.val.property,v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance labels_finite (t : Data) (s : Bool) (n j : ℕ) : Finite (Labels t s n j) := by
  haveI := scene_finite (body t s) n
  haveI : Finite (Mass t s n) := Finite.of_equiv _ (equivSites t s n).symm
  exact Finite.of_equiv _ (byGrade t s n j).symm

end Nodes

end Persist.Horizon
