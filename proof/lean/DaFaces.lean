import DaGeometry

noncomputable section
namespace Persist.CentralJoin
open GeoJoin Harmonic Harmonic.Face MvPolynomial Finset
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 225000

variable {P Q : Body} {n j : ℕ}

def atNeg (P Q : Body) (v : ℝ) : (fuse P Q).A → Form Q
  | none => C v
  | some (.inl _) => 0
  | some (.inr i) => X i

lemma fixedNeg (P Q : Body) (v : ℝ) : Axis.Fixed (inclR P Q) (atNeg P Q v) := fun _ => rfl

lemma outNeg (P Q : Body) (v : ℝ) : Axis.Outside (inclR P Q) (atNeg P Q v) := by
  rintro (_|(_|_)) h
  · exact ⟨v,rfl⟩
  · exact ⟨0,(map_zero C).symm⟩
  exact False.elim (h ⟨_,rfl⟩)

lemma eval_neg_face (P Q : Body) (n : ℕ) (b : Pt Q) (G : Form (D P Q)) :
    eval (fun i => (b i : ℝ)) (aeval (atNeg P Q (-(n:ℝ))) G) =
      eval (fun i => (pack P Q (-(n:ℤ)) 0 b i : ℝ)) G := by
  rw [Face.eval_sub]
  suffices (fun i => eval (fun j => (b j : ℝ)) (atNeg P Q (-(n:ℝ)) i)) =
      (fun i => (pack P Q (-(n:ℤ)) 0 b i : ℝ)) by rw [this]; rfl
  funext i
  rcases i with _|(_|_) <;> simp [atNeg,pack]

theorem left_part (Q : Body) {F : Form P} (hf : F ∈ part P n j) :
    left P Q F ∈ part (D P Q) n j := by
  refine ⟨IsHomogeneous.rename_isHomogeneous hf.1,?_⟩
  intro G hg hz
  change Moments.test G (rename (inclL P Q) F) = 0
  erw [Moments.symmetric,Axis.adjoint (fixedL P Q n) (outL P Q n) (Or.inr ⟨hf.1,hg⟩),
    Moments.symmetric]
  refine hf.2 _ ((Axis.degree (fixedL P Q n) (outL P Q n) G).trans hg) ?_
  intro a ha
  erw [eval_atL]
  exact hz _ (left_mem Q ha)

theorem right_part (P : Body) {F : Form Q} (hf : F ∈ part Q n j) :
    right P Q F ∈ part (D P Q) n j := by
  refine ⟨IsHomogeneous.rename_isHomogeneous hf.1,?_⟩
  intro G hg hz
  change Moments.test G (rename (inclR P Q) F) = 0
  erw [Moments.symmetric,Axis.adjoint (fixedNeg P Q (-(n:ℝ))) (outNeg P Q (-(n:ℝ)))
    (Or.inr ⟨hf.1,hg⟩),Moments.symmetric]
  refine hf.2 _ ((Axis.degree (fixedNeg P Q (-(n:ℝ))) (outNeg P Q (-(n:ℝ))) G).trans hg) ?_
  intro b hb
  erw [eval_neg_face]
  exact hz _ (right_mem P hb)

theorem dropL_part (p : Quant P) (q : Quant Q) {F : Form (D P Q)}
    (hf : F ∈ part (D P Q) n j) : dropL P Q F ∈ part P n j := by
  refine ⟨Axis.hom (fixedL P Q 0) (zeroL P Q) hf.1,?_⟩
  intro G hg hz
  change Moments.test G (aeval (atL P Q 0) F) = 0
  rw [←Axis.adjoint (j:=j) (fixedL P Q 0) (outL P Q 0) (Or.inl (zeroL P Q))]
  refine hf.2 _ ((totalDegree_rename_le ..).trans hg) ?_
  intro x hx
  erw [eval_rename]
  exact hz _ (left_proj p q hx)

theorem dropR_part (p : Quant P) (q : Quant Q) {F : Form (D P Q)}
    (hf : F ∈ part (D P Q) n j) : dropR P Q F ∈ part Q n j := by
  refine ⟨Axis.hom (fixedR P Q) (zeroR P Q) hf.1,?_⟩
  intro G hg hz
  change Moments.test G (aeval (atR P Q) F) = 0
  rw [←Axis.adjoint (j:=j) (fixedR P Q) (outR P Q) (Or.inl (zeroR P Q))]
  refine hf.2 _ ((totalDegree_rename_le ..).trans hg) ?_
  intro x hx
  erw [eval_rename]
  exact hz _ (right_proj p q hx)

end Persist.CentralJoin
