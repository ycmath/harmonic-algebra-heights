import HaCuts
import HdTail

noncomputable section
namespace Persist.Sheets
open GeoJoin Harmonic Finset Growth
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 250000
namespace Tiles
open Stack MvPolynomial UnitGap.Stairs
open _root_.Referee.Graded (pairing_iff)
variable {t : Spec} {m : ℕ}

variable {σ τ I : Type} [Fintype σ] [Fintype τ]

lemma localized (e : σ ↪ τ) (v : τ → Mp σ) (Z : I → τ → ℤ)
    (hi : Face.Axis.Fixed e v) (ho : Face.Axis.Outside e v)
    (a : σ) (k : ℕ)
    (hu : ∀ H : Mp τ, H.totalDegree ≤ k →
      (∀ i, eval (realAt (Z i)) H=0) → aeval v H=0) :
    Moments.Harm (fun i => realAt (Z i)) k ((X (e a))^k) := by
  rw [←rename_X e a,←map_pow]
  have hh : (X a ^ k : Mp σ).IsHomogeneous k := isHomogeneous_X_pow _ _
  refine ⟨hh.rename_isHomogeneous,(pairing_iff _ _ (Moments.test_hom
    hh.rename_isHomogeneous)).mpr ?_⟩
  intro H hd hz
  rw [Face.Axis.adjoint hi ho (Or.inr ⟨hh,hd⟩),hu H hd hz,map_zero]

lemma straight (Z : I → τ → ℤ) (a : τ) (m : ℕ) (u : τ → ℤ)
    (h : ∀ i : ℕ, i ≤ m → ∃ p : I, ∀ j, Z p j =
      if j=a then u a+(i:ℤ) else u j) :
    Moments.Harm (fun p => realAt (Z p)) m (X a ^ m) := by
  let e : Unit ↪ τ := ⟨fun _ => a,fun _ _ _ => rfl⟩
  let v : τ → Mp Unit := fun j => if j=a then X () else C (u j:ℝ)
  have hi : Face.Axis.Fixed e v := fun _ => by simp [v,e]
  have ho : Face.Axis.Outside e v := by
    intro j hj
    exact ⟨_,if_neg (show j ≠ a from fun hh => hj ⟨(),hh.symm⟩)⟩
  refine localized e v Z hi ho () m ?_
  intro H hd hz
  apply grid (fun _ => u a) _ ((Face.Axis.degree hi ho H).trans hd)
  intro y hy
  obtain ⟨p,hp⟩ := h (y ()) (by simpa using hy)
  rw [Face.eval_sub]
  have eq : (fun j => eval (realAt (add (fun _ => u a) y)) (v j))=realAt (Z p) := by
    funext j
    by_cases hj : j=a
    · subst j;simp [v,realAt,hp,add]
    simp [v,hj,realAt,hp]
  rw [eq];exact hz p

end Tiles

end Persist.Sheets
