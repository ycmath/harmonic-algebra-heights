import DcCorner
import DhFacets
import DhLaw
import HaCuts

noncomputable section
namespace Persist.CentralJoin
open GeoJoin Harmonic Finset Growth
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 250000

open Growth.Parity

/-- A realization accompanied by its entire first row, subsequent
    rows at all positive grades, and the actual two obstruction values.
    Mass is one more than dimension so it is additive. -/
structure Book (m e z : ℕ) (f : ℕ → ℤ) where
  obj : Body
  grid : Quant obj
  faces : UnitWalls obj
  size : dim obj+1=m
  fee : Price obj e
  start : ∀ j : ℕ, adjust obj j = f j
  later : ∀ n j : ℕ, 2 ≤ n → genCount obj n j = if j=4*n-1 then z else 0

variable {m e z k l y : ℕ} {f g : ℕ → ℤ}

def pointVec (j : ℕ) := (if j=1 then 1 else 0 : ℤ)+(if j=2 then 1 else 0)

lemma point_gen (n j : ℕ) (hn : 0 < n) :
    genCount GeoJoin.pure n j=if n=1 ∧ j=0 then 1 else 0 := by
  haveI := valid_ne valid_pure
  haveI := scene_finite GeoJoin.pure n
  have hr : rankJump GeoJoin.pure (inside GeoJoin.pure n) j = if j=0 then 1 else 0 := by
    have one (i : ℕ) : Module.finrank ℝ (evalOn GeoJoin.pure (inside GeoJoin.pure n) i) = 1 := by
      haveI := Fintype.ofFinite (Scene GeoJoin.pure n)
      have h : evalOn GeoJoin.pure (inside GeoJoin.pure n) i = ⊤ := by
        apply top_unique
        intro F _
        let u : Scene GeoJoin.pure n := ⟨0,inside_pure ..⟩
        refine ⟨MvPolynomial.C (F u),by simp,?_⟩
        intro v
        have h : u=v := Subtype.ext (funext fun w => Empty.elim w)
        rw [MvPolynomial.eval_C,h]
      rw [h,finrank_top,Module.finrank_pi,←Nat.card_eq_fintype_card]
      exact pure_card _
    rw [rankJump,one,one];split <;> rfl
  by_cases he : n=1
  · subst n
    rw [Profile.unit_height,hr];simp
  rw [if_neg (by simp [he])]
  by_cases hj : j=0
  · exact Collision.low_zero _ _ _ (by omega) (by omega)
  have h := genCount_add GeoJoin.pure n j
  rw [part_rank,hr,if_neg hj] at h
  omega

def pointBook : Book 1 0 0 pointVec :=
  ⟨_,pure_quant,point_walls,by rw [dim_valid valid_pure];simp [GeoJoin.pure],
    by obtain ⟨h,_,hx,_⟩ := Cap.point_mark.degrees;exact ⟨h,by simpa using hx⟩,by
      intro j;rw [adjust,point_gen _ _ one_pos,pointVec,extra]
      split_ifs <;> omega, by
      intro n j hn; rw [point_gen n j (by omega)];split_ifs <;> omega⟩

end Persist.CentralJoin
