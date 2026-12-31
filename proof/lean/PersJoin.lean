import PersJoinAffine
import PersJoinSeries

/-!
Free joins for arbitrary nonempty lattice polytopes. Moving a vertex
of each factor to the origin is a shear of the join at every dilate.
The shear and its inverse have degree one, including on height zero
and height n, so the original evaluation ranks are unchanged.
-/
noncomputable section
namespace Persist
open GeoJoin
open Reeve (GradedSeries binomialFactor)
open scoped Classical
set_option maxHeartbeats 1700000

namespace Join
open MvPolynomial
variable {P Q R W : Body} {S T : Type} {n : ℕ}

def shear (a : S → ℤ) (b : T → ℤ) (n : ℕ) (x : Option (S ⊕ T) → ℤ) :
    Option (S ⊕ T) → ℤ
  | none => x none
  | some (.inl j) => x (some (.inl j)) + x none * a j
  | some (.inr k) => x (some (.inr k)) + ((n : ℤ) - x none) * b k

theorem shear_coords (a : S → ℤ) (b : T → ℤ) (n : ℕ) :
    AffCoords (shear a b n) := by
  rintro (_|j|k)
  · exact ⟨X none, (totalDegree_X _).le, fun x => by simp [shear]⟩
  · refine ⟨X (some (.inl j)) + X none * C (a j : ℂ), ?_, ?_⟩
    · apply (totalDegree_add ..).trans
      apply max_le (totalDegree_X _).le
      exact (totalDegree_mul ..).trans (by rw [totalDegree_X,totalDegree_C])
    · intro x
      simp [shear]
  · refine ⟨X (some (.inr k)) + (C (n : ℂ) - X none) * C (b k : ℂ), ?_, ?_⟩
    · apply (totalDegree_add ..).trans
      apply max_le (totalDegree_X _).le
      apply (totalDegree_mul ..).trans
      rw [totalDegree_C,add_zero]
      exact (totalDegree_sub ..).trans (by rw [totalDegree_C,totalDegree_X]; decide)
    · intro x
      simp [shear]

theorem shear_inverse (a : S → ℤ) (b : T → ℤ) (n : ℕ) :
    Function.LeftInverse (shear (-a) (-b) n) (shear a b n) := by
  intro x
  funext j
  rcases j with _|(_|_) <;> simp [shear]

theorem shear_point (a : Pt P) (b : Pt Q) (i : ℕ) (hi : i ≤ n) (x : Pt P) (y : Pt Q) :
    shear a b n (point P Q i x y) =
    point P Q i (offset a i x) (offset b (n-i) y) := by
  funext j
  rcases j with _|(_|_) <;> simp [shear,point,offset,Nat.cast_sub hi]

theorem point_shifted (a : Pt P) (b : Pt Q) (i : ℕ) (x : Pt P) (y : Pt Q) :
    point P Q i x y = point (shifted P a) (shifted Q b) i x y := by
  funext j
  change Option (P.A ⊕ Q.A) at j
  rcases j with _|(_|_) <;> rfl

theorem section_maps (A : ℕ → Pt P → Pt R) (B : ℕ → Pt Q → Pt W)
    (ha : ∀ i, Maps P R i (A i)) (hb : ∀ i, Maps Q W i (B i))
    (F : Pt (fuse P Q) → Pt (fuse R W))
    (hF : ∀ i, i ≤ n → ∀ x y, F (point P Q i x y) = point R W i (A i x) (B (n-i) y)) :
    Maps (fuse P Q) (fuse R W) n F := by
  intro z hz
  obtain ⟨i,x,y,hi,hx,hy,rfl⟩ := split_point hz
  rw [hF i hi]
  have h := inside_point (ha i x hx) (hb (n-i) y hy)
  rwa [Nat.add_sub_of_le hi] at h

theorem models_shear {E : GradedSeries} (hE : Models (fuse P Q) E) (a : Pt P) (b : Pt Q) :
    Models (fuse (shifted P a) (shifted Q b)) E := by
  apply transport hE
  intro n
  refine ⟨shear a b n, shear (-a) (-b) n, ?_, ?_,
    shear_coords a b n,shear_coords (-a) (-b) n,shear_inverse a b n,?_⟩
  · exact section_maps (P := P) (Q := Q) (R := shifted P a) (W := shifted Q b)
      (offset a) (offset b) (shift_map P a) (shift_map Q b)
      (shear a b n) (fun i hi x y => (shear_point a b i hi x y).trans (point_shifted a b i _ _))
  · exact section_maps (P := shifted P a) (Q := shifted Q b) (R := P) (W := Q)
      (offset (-a)) (offset (-b)) (unshift_map P a) (unshift_map Q b)
      (shear (-a) (-b) n) (fun i hi x y => by
        rw [←point_shifted a b i x y]
        exact shear_point (-a) (-b) i hi x y)
  · simpa only [neg_neg] using shear_inverse (-a) (-b) n

theorem based_shift (P : Body) (v : P.V) : Based (shifted P (-P.mat v)) :=
  ⟨v, add_neg_cancel (P.mat v)⟩

end Join

/-- The Reiner–Rhoades free-join identity with the original real evaluation
filtration. No full-dimensionality, simplex, or IDP assumption is required. -/
theorem join_law {P Q : Body} [Nonempty P.V] [Nonempty Q.V] {A B C : GradedSeries}
    (hA : Models P A) (hB : Models Q B) (hC : Models (fuse P Q) C) :
    binomialFactor 1 1 * C = binomialFactor 1 0 * A * B := by
  obtain ⟨v⟩ := (inferInstance : Nonempty P.V)
  obtain ⟨w⟩ := (inferInstance : Nonempty Q.V)
  exact Join.based_law (Join.based_shift P v) (Join.based_shift Q w)
    (Join.models_shift hA _) (Join.models_shift hB _) (Join.models_shear hC _ _)

end Persist
