import RhFacePair

/- The two face inclusions and coordinate restrictions of the join. -/
noncomputable section
namespace Persist.Harmonic.Face
open GeoJoin MvPolynomial
open scoped Classical
set_option maxHeartbeats 1600000

def inclL (P Q : Body) : P.A ↪ (fuse P Q).A :=
  ⟨fun i => some (.inl i),fun _ _ h => Sum.inl_injective (Option.some.inj h)⟩
def inclR (P Q : Body) : Q.A ↪ (fuse P Q).A :=
  ⟨fun i => some (.inr i),fun _ _ h => Sum.inr_injective (Option.some.inj h)⟩

def left (P Q : Body) : Form P →ₐ[ℝ] Form (fuse P Q) := rename (inclL P Q)
def right (P Q : Body) : Form Q →ₐ[ℝ] Form (fuse P Q) := rename (inclR P Q)

def atL (P Q : Body) (t : ℝ) : (fuse P Q).A → Form P
  | none => C t
  | some (.inl i) => X i
  | some (.inr _) => 0

def atR (P Q : Body) : (fuse P Q).A → Form Q
  | none => 0
  | some (.inl _) => 0
  | some (.inr j) => X j

def dropL (P Q : Body) : Form (fuse P Q) →ₐ[ℝ] Form P := aeval (atL P Q 0)
def dropR (P Q : Body) : Form (fuse P Q) →ₐ[ℝ] Form Q := aeval (atR P Q)

lemma fixedL (P Q : Body) (t : ℝ) : Axis.Fixed (inclL P Q) (atL P Q t) := fun _ => rfl
lemma fixedR (P Q : Body) : Axis.Fixed (inclR P Q) (atR P Q) := fun _ => rfl

lemma outL (P Q : Body) (t : ℝ) : Axis.Outside (inclL P Q) (atL P Q t) := by
  rintro (_|(_|_)) h
  · exact ⟨t,rfl⟩
  · exact False.elim (h ⟨_,rfl⟩)
  exact ⟨0,(map_zero C).symm⟩

lemma zeroL (P Q : Body) : Axis.ZeroOutside (inclL P Q) (atL P Q 0) := by
  rintro (_|(_|_)) h
  · exact map_zero C
  · exact False.elim (h ⟨_,rfl⟩)
  rfl

lemma zeroR (P Q : Body) : Axis.ZeroOutside (inclR P Q) (atR P Q) := by
  rintro (_|(_|_)) h
  · rfl
  · rfl
  exact False.elim (h ⟨_,rfl⟩)

lemma outR (P Q : Body) : Axis.Outside (inclR P Q) (atR P Q) :=
  fun k hk => ⟨0,(zeroR P Q k hk).trans (map_zero C).symm⟩

theorem dropL_left (P Q : Body) (F : Form P) : dropL P Q (left P Q F) = F :=
  Axis.fixed_rename (fixedL P Q 0) F
theorem dropR_right (P Q : Body) (F : Form Q) : dropR P Q (right P Q F) = F :=
  Axis.fixed_rename (fixedR P Q) F

theorem dropL_right_eq (P Q : Body) (F : Form Q) :
    dropL P Q (right P Q F) = C (coeff 0 F) := by
  rw [dropL,right,aeval_rename,show atL P Q 0 ∘ inclR P Q = 0 from rfl,aeval_zero,
    algebraMap_eq,constantCoeff_eq]

theorem dropR_left_eq (P Q : Body) (F : Form P) :
    dropR P Q (left P Q F) = C (coeff 0 F) := by
  rw [dropR,left,aeval_rename,show atR P Q ∘ inclL P Q = 0 from rfl,aeval_zero,
    algebraMap_eq,constantCoeff_eq]

theorem dropL_right (P : Body) {Q : Body} {n j : ℕ} {F : Form Q} (hj : 0<j)
    (hf : F ∈ part Q n j) : dropL P Q (right P Q F) = 0 := by
  rw [dropL_right_eq,IsHomogeneous.coeff_eq_zero hf.1 (by simpa using hj.ne),map_zero]

theorem dropR_left (Q : Body) {P : Body} {n j : ℕ} {F : Form P} (hj : 0<j)
    (hf : F ∈ part P n j) : dropR P Q (left P Q F) = 0 := by
  rw [dropR_left_eq,IsHomogeneous.coeff_eq_zero hf.1 (by simpa using hj.ne),map_zero]

end Persist.Harmonic.Face
