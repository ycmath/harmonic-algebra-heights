import RhFaceMaps

/- The actual lattice sections on the two faces, and the two coordinate
   projections. Padding the latter uses membership of the origin alone. -/
noncomputable section
namespace Persist.Harmonic.Face
open GeoJoin MvPolynomial Finset
open scoped Classical
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000

lemma eval_sub {σ τ : Type} (x : σ → ℝ) (v : τ → MvPolynomial σ ℝ) (G : MvPolynomial τ ℝ) :
    eval x (aeval v G) = eval (fun i => eval x (v i)) G := by
  change aeval x (aeval v G) = aeval (fun i => aeval x (v i)) G
  rw [comp_aeval_apply]

lemma eval_atL (P Q : Body) (n : ℕ) (a : Pt P) (G : Form (fuse P Q)) :
    eval (fun i => (a i : ℝ)) (aeval (atL P Q n) G) =
      eval (fun i => (point P Q n a 0 i : ℝ)) G := by
  rw [eval_sub]
  suffices (fun i => eval (fun j => (a j : ℝ)) (atL P Q n i)) =
      (fun i => (point P Q n a 0 i : ℝ)) by rw [this]
  funext i
  rcases i with _|(_|_) <;> simp [atL,point]

variable {P Q : Body} {n j : ℕ}

end Persist.Harmonic.Face
