import RhDirect
import RhSeed

/-! The apolar subspace used by the actual graded algebra agrees with
the orthogonal of the leading ideal on each homogeneous component. -/
noncomputable section
namespace Persist.Harmonic
open GeoJoin MvPolynomial
open _root_.Referee.Graded (grI pairing_iff)
open scoped Classical
set_option maxHeartbeats 1900000

def coords (P : Body) (n : ℕ) (x : Scene P n) : P.A → ℝ :=
  fun i => (x.val i : ℝ)

variable {P : Body} {n m j k : ℕ} {F G : Form P}

theorem part_iff (P : Body) (n j : ℕ) (F : Form P) :
    F ∈ part P n j ↔ Moments.Harm (coords P n) j F := by
  constructor
  · intro h
    refine ⟨h.1,(pairing_iff _ _ (Moments.test_hom h.1)).mpr ?_⟩
    intro H hd hz
    rw [Moments.symmetric]
    exact h.2 H hd (fun x hx => hz ⟨x,hx⟩)
  intro h
  refine ⟨h.1,?_⟩
  intro H hd hz
  change Moments.test H F = 0
  rw [Moments.symmetric]
  exact h.on_zero hd (fun i => hz _ i.property)

theorem sum_closed (P : Body) : Moments.sums (coords P) := by
  intro n m x y
  refine ⟨⟨x.val+y.val,inside_add x.property y.property⟩,?_⟩
  funext i
  exact Int.cast_add _ _

theorem part_mul (hf : F ∈ part P n j) (hg : G ∈ part P m k) :
    F*G ∈ part P (n+m) (j+k) := by
  haveI := scene_finite P
  exact (part_iff _ _ _ _).mpr (Moments.product ((part_iff _ _ _ _).mp hf)
    ((part_iff _ _ _ _).mp hg) (sum_closed P n m))

theorem one_mem (P : Body) (n : ℕ) [Nonempty P.V] : 1 ∈ part P n 0 := by
  obtain ⟨v⟩ := (inferInstance : Nonempty P.V)
  have hx : inside P n (fun j => (n : ℤ) * P.mat v j) := by
    refine ⟨fun i => if i=v then (n:ℝ) else 0,?_,?_,?_⟩
    · intro i
      dsimp
      split <;> positivity
    · simp
    intro j
    simp [ite_mul,node]
  exact (part_iff _ _ _ _).mpr (Moments.harm_one ⟨_,hx⟩)

theorem pieces_eq (P : Body) : pieces P = Moments.pieces (coords P) := by
  ext U
  constructor
  · rintro ⟨n,j,F,hF,rfl⟩
    exact ⟨n,j,F,(part_iff _ _ _ _).mp hF,rfl⟩
  rintro ⟨n,j,F,hF,rfl⟩
  exact ⟨n,j,F,(part_iff _ _ _ _).mpr hF,rfl⟩

/-- The actual algebra equals the coefficientwise direct sum of the
orthogonal spaces of the leading ideals, at every height. -/
theorem direct_algebra (P : Body) :
    (algebra P).toSubmodule = Moments.direct (coords P) := by
  haveI := scene_finite P
  let z : Scene P 0 := ⟨0,inside_zero P⟩
  rw [algebra,pieces_eq,← Moments.direct_eq _ z (sum_closed P)]
  rfl

theorem algebra_span (P : Body) :
    (algebra P).toSubmodule = Submodule.span ℝ (pieces P) := by
  rw [direct_algebra,pieces_eq,Moments.direct_span]

end Persist.Harmonic
