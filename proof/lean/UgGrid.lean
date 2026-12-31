import UgSites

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
abbrev Tile (m : ℕ) := {p : ℕ × (Fin 2 → ℕ) // p.1 + ∑ y,p.2 y ≤ m}
instance inhabited (m : ℕ) : Nonempty (Tile m) :=
  ⟨⟨(0,0),by simp⟩⟩
instance tile_finite (m : ℕ) : Finite (Tile m) := by
  let f (p : Tile m) : Fin (m+1) × (Fin 2 → Fin (m+1)) :=
    (⟨p.val.1,by have := p.property;omega⟩,fun y =>
      ⟨p.val.2 y,by
        have he := single_le_sum (f:=p.val.2) (fun _ _ => Nat.zero_le _) (mem_univ y)
        have := p.property
        omega⟩)
  refine Finite.of_injective f ?_
  intro p r h
  exact Subtype.ext (Prod.ext (congrArg (fun x => x.1.val) h)
    (funext fun y => congrArg (fun x => (x.2 y).val) h))

def bare (t : Data) (β : Slots t → ℤ) (s : Bool) (m : ℕ) (p : Tile m) : Ax t → ℤ :=
  if s then
    pack (atX true p.val.1:ℤ)
      (off true p.val.1 + p.val.2 0) (off true p.val.1 + p.val.2 1) 0 0 β
  else pack (p.val.1:ℤ) 0 0 0 0 β

def spot (t : Data) (β : Slots t → ℤ) (s : Bool) (n : ℕ) (a : Ax t) (m : ℕ) (p : Tile m) : Ax t → ℤ :=
  match a with
  | none => bare t β s m p - n • centre t s
  | some j => fun b => if b = some j then (p.val.1:ℤ) else 0

def attach2 (t : Data) : Option (Fin 2) ↪ Ax t where
  toFun i := i.elim none (fun j => if j=0 then some none else some (some none))
  inj' := by
    rintro (_|a) (_|b)
    all_goals try fin_cases a
    all_goals try fin_cases b
    all_goals simp

def substZ (t : Data) (β : Slots t → ℤ) (n : ℕ) : Ax t → Mp (Option (Fin 2)) :=
  pack (X none) (X (some 0)) (X (some 1)) (C (-(n:ℝ))) (fun _ => C (-(n:ℝ)))
    (fun j => C ((β j:ℝ)-n))

lemma local_tilt (t : Data) (β : Slots t → ℤ) (n m : ℕ) :
    Moments.Harm (fun p => realAt (spot t β true n none m p)) m (X none ^ m) := by
  have hi : Face.Axis.Fixed (attach2 t) (substZ t β n) := by
    rintro (_|i)
    · rfl
    fin_cases i <;> rfl
  have ho : Face.Axis.Outside (attach2 t) (substZ t β n) := by
    rintro (_|(_|(_|(_|i|j)))) h
    · exact (h ⟨none,rfl⟩).elim
    · exact (h ⟨some 0,rfl⟩).elim
    · exact (h ⟨some 1,rfl⟩).elim
    all_goals exact ⟨_,rfl⟩
  refine Sheets.Tiles.localized (attach2 t) (substZ t β n) (spot t β true n none m) hi ho none m ?_
  intro H hd hu
  let x (i : ℕ) := (atX true i:ℤ) - n
  let y (i : ℕ) : Fin 2 → ℤ := fun _ => off true i
  have hinj : Function.Injective x := by
    intro a b e
    exact UnitGap.turn_inj (Int.ofNat_inj.mp (sub_left_inj.mp e))
  apply moving x y hinj _ ((Face.Axis.degree hi ho H).trans hd)
  intro i p hp
  rw [Face.eval_sub]
  let r : Tile m := ⟨(i,p),hp⟩
  have h : (fun j => eval (realAt (nodeAt x y i p)) (substZ t β n j)) =
      realAt (spot t β true n none m r) := by
    funext j
    rcases j with _|(_|(_|(_|i|j))) <;>
      simp [substZ,pack,realAt,nodeAt,x,y,site,add,spot,bare,centre,r]
  rw [h];exact hu r

end Nodes

end Persist.Horizon
