import RhMoments
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! The direct sum of the inverse systems of the actual leading
ideals, in an arbitrary finite ambient dimension. Generalizes DirectCore. -/
noncomputable section
namespace Persist.Harmonic.Moments
open _root_.Referee.Graded MvPolynomial Finset
open scoped Classical
set_option maxHeartbeats 2000000
variable {σ : Type} [Fintype σ]
variable {ι : Type} {Z : ι → (σ → ℝ)} {F G : R σ} {d : ℕ}

lemma symmetric (F G : R σ) : test F G = test G F := by
  rw [test_alt]
  change _ = ∑ a ∈ G.support, fac a * coeff a G * coeff a F
  exact sum_congr rfl fun _ _ => by ring

lemma adjoint (F G : R σ) (d : ℕ) :
    test F (homogeneousComponent d G) = test (homogeneousComponent d F) G := by
  have hs : (homogeneousComponent d F).support ⊆ F.support := by
    intro a ha
    rw [mem_support_iff,coeff_homogeneousComponent] at ha
    split at ha
    · exact mem_support_iff.mpr ha
    exact False.elim (ha rfl)
  have he : test (homogeneousComponent d F) G =
      ∑ a ∈ F.support, fac a * coeff a (homogeneousComponent d F) * coeff a G := by
    apply sum_subset hs
    intro a _ ha
    rw [mem_support_iff,not_not] at ha
    rw [ha,mul_zero,zero_mul]
  rw [he]
  change (∑ a ∈ F.support, fac a * coeff a F * coeff a (homogeneousComponent d G)) = _
  refine sum_congr rfl fun a _ => ?_
  rw [coeff_homogeneousComponent,coeff_homogeneousComponent]
  split <;> ring

/-- Ordinary orthogonal complement in the dual variables, with factorial
    weights, including inhomogeneous forms. -/
def orth (Z : ι → (σ → ℝ)) : Submodule ℝ (R σ) where
  carrier := {F | ∀ H ∈ grI Z, test H F = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun hf hg H hH => by rw [map_add,hf H hH,hg H hH,zero_add]
  smul_mem' := fun c _ hf H hH => by rw [map_smul,hf H hH,smul_zero]

lemma orth_component (hf : F ∈ orth Z) (d : ℕ) :
    Harm Z d (homogeneousComponent d F) := by
  refine ⟨homogeneousComponent_isHomogeneous _ _,?_⟩
  intro H hH
  obtain ⟨f,hd,hz,he⟩ := gr_lift hH d
  rw [symmetric,adjoint,he]
  exact hf _ (top_mem hd hz)

lemma Harm.orth (h : Harm Z d F) : F ∈ orth Z := by
  intro H hH
  rw [symmetric]
  exact h.2 H hH

lemma harm_one (i : ι) : Harm Z 0 1 := by
  have ho := isHomogeneous_one σ ℝ
  refine ⟨ho,(pairing_iff _ _ (test_hom ho)).mpr ?_⟩
  intro H hH hZ
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hH)
  have hz := hZ i
  rw [he,eval_C] at hz
  rw [he,hz,map_zero,map_zero]

abbrev Big (σ : Type) := Polynomial (R σ)
variable {I : ℕ → Type} (S : ∀ n, I n → (σ → ℝ))

/-- Polynomial height support is automatically finite, hence these
    coefficientwise conditions specify an algebraic direct sum. -/
def direct : Submodule ℝ (Big σ) where
  carrier := {U | ∀ n, U.coeff n ∈ orth (S n)}
  zero_mem' := fun n => by rw [Polynomial.coeff_zero]; exact (orth _).zero_mem
  add_mem' := fun hu hv n => by rw [Polynomial.coeff_add];exact (orth _).add_mem (hu n) (hv n)
  smul_mem' := fun c _ hu n => by rw [Polynomial.coeff_smul];exact (orth _).smul_mem _ (hu n)

def pieces : Set (Big σ) :=
  {U | ∃ n d : ℕ, ∃ F : R σ, Harm (S n) d F ∧ U = Polynomial.monomial n F}

lemma piece_mem : pieces S ⊆ (direct S : Set (Big σ)) := by
  rintro _ ⟨n,d,F,hF,rfl⟩ k
  rw [Polynomial.coeff_monomial]
  split
  · next h =>
    subst k
    exact hF.orth
  exact (orth _).zero_mem

theorem direct_span : direct S = Submodule.span ℝ (pieces S) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr (piece_mem S))
  intro U hU
  rw [←Polynomial.sum_monomial_eq U]
  unfold Polynomial.sum
  apply Submodule.sum_mem
  intro n _
  change Polynomial.monomial n (U.coeff n) ∈ Submodule.span ℝ (pieces S)
  rw [←sum_homogeneousComponent (U.coeff n),map_sum]
  apply Submodule.sum_mem
  intro d _
  exact Submodule.subset_span ⟨n,d,_,orth_component (hU n) d,rfl⟩

def sums : Prop := ∀ (n m : ℕ) (i : I n) (j : I m),
  ∃ k : I (n+m), S (n+m) k = S n i + S m j

lemma unit_mem (i : I 0) : (1 : Big σ) ∈ direct S := by
  apply piece_mem S
  exact ⟨0,0,1,harm_one i,by rw [Polynomial.monomial_zero_left,map_one]⟩

theorem direct_mul [∀ n, Finite (I n)] (h : sums S)
    (U W : Big σ) (hu : U ∈ direct S) (hw : W ∈ direct S) : U*W ∈ direct S := by
  rw [direct_span] at hu hw
  refine Submodule.span_induction₂ (p:=fun U W _ _ => U*W ∈ direct S)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hu hw
  · rintro _ _ ⟨n,d,F,hF,rfl⟩ ⟨m,e,G,hG,rfl⟩
    rw [Polynomial.monomial_mul_monomial]
    exact piece_mem S ⟨n+m,d+e,_,product hF hG (h n m),rfl⟩
  · intro y _
    rw [zero_mul]
    exact (direct S).zero_mem
  · intro x _
    rw [mul_zero]
    exact (direct S).zero_mem
  · intro x y z _ _ _ hx hy
    rw [add_mul]
    exact (direct S).add_mem hx hy
  · intro x y z _ _ _ hy hz
    rw [mul_add]
    exact (direct S).add_mem hy hz
  · intro c x y _ _ hx
    rw [smul_mul_assoc]
    exact (direct S).smul_mem c hx
  intro c x y _ _ hy
  rw [mul_smul_comm]
  exact (direct S).smul_mem c hy

def harmonic [∀ n, Finite (I n)] (i : I 0) (h : sums S) : Subalgebra ℝ (Big σ) :=
  (direct S).toSubalgebra (unit_mem S i) (direct_mul S h)

theorem direct_eq [∀ n, Finite (I n)] (i : I 0) (h : sums S) :
    harmonic S i h = Algebra.adjoin ℝ (pieces S) := by
  refine le_antisymm ?_ (Algebra.adjoin_le (piece_mem S))
  change direct S ≤ (Algebra.adjoin ℝ (pieces S)).toSubmodule
  rw [direct_span]
  exact Submodule.span_le.mpr (fun _ hx => Algebra.subset_adjoin hx)

end Persist.Harmonic.Moments
