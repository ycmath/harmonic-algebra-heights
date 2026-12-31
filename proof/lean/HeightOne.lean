import Decision

noncomputable section
open GeoJoin Persist Persist.Harmonic Finset MvPolynomial
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 240000
namespace RefereeAudit
variable {P : Body}

def heightOne (P : Body) : Set (Big P) :=
  {Y | ∃ j, ∃ F ∈ part P 1 j, Y = Polynomial.monomial 1 F}

lemma low_to_one {F : Form P} {j : ℕ} (hf : F ∈ part P 0 j) :
    Polynomial.monomial 0 F ∈ Algebra.adjoin ℝ (heightOne P) := by
  by_cases hj : j = 0
  · subst j
    have h := totalDegree_eq_zero_iff_eq_C.mp
      (Nat.eq_zero_of_le_zero (IsHomogeneous.totalDegree_le hf.1))
    rw [h,Polynomial.monomial_zero_left]
    exact (Algebra.adjoin ℝ (heightOne P)).algebraMap_mem (MvPolynomial.constantCoeff F)
  rw [Face.height_zero (by omega : 0 < j) hf,map_zero]
  exact Subalgebra.zero_mem _

theorem generated_at_one (P : Body) (h : ∀ n j, 2 ≤ n → genCount P n j = 0) :
    Algebra.adjoin ℝ (heightOne P) = algebra P := by
  let T := Algebra.adjoin ℝ (heightOne P)
  refine le_antisymm (Algebra.adjoin_mono ?_) (Algebra.adjoin_le ?_)
  · rintro _ ⟨j,F,hF,rfl⟩
    exact ⟨1,j,F,hF,rfl⟩
  rintro _ ⟨n,j,F,hF,rfl⟩
  change Polynomial.monomial n F ∈ T
  induction n using Nat.strong_induction_on generalizing F j with
  | h n ih =>
    by_cases hn : n=0
    · subst n
      exact low_to_one hF
    by_cases h₁ : n=1
    · subst n
      exact Algebra.subset_adjoin ⟨j,F,hF,rfl⟩
    haveI := part_finite P n j
    have e : old P n j = part P n j := by
      apply Submodule.eq_of_le_of_finrank_le (old_le ..)
      have he := genCount_add P n j
      rw [h n j (by omega),zero_add] at he
      exact he.ge
    have le : Algebra.adjoin ℝ (earlierPieces P n) ≤ T := by
      apply Algebra.adjoin_le
      rintro _ ⟨m,k,hm,G,hG,rfl⟩
      exact ih m hm k G hG
    exact le (products_in_earlier (P:=P) (N:=n) (J:=j) (show F ∈ old P n j by rw [e];exact hF))

/-- The whole first row, unlike an arbitrary infinite collection of
    generators, has a finite spanning set. -/
theorem first_is_fg (P : Body) : (Algebra.adjoin ℝ (heightOne P)).FG := by
  have base (j : ℕ) : ∃ s : Finset (Form P), Submodule.span ℝ (s : Set (Form P)) =
      part P 1 j := Module.Finite.iff_fg.mp (part_finite P 1 j)
  choose B hb using base
  let m := (PowerSeries.coeff 1 (grades P)).natDegree
  let s := (Finset.range (m+1)).biUnion fun j => (B j).image (Polynomial.monomial 1)
  refine ⟨s,le_antisymm (Algebra.adjoin_mono ?_) (Algebra.adjoin_le ?_)⟩
  · intro X hx
    obtain ⟨j,_,hY⟩ := Finset.mem_biUnion.mp (show X ∈ s from hx)
    obtain ⟨F,hF,rfl⟩ := Finset.mem_image.mp hY
    exact ⟨j,F,by rw [←hb j];exact Submodule.subset_span hF,rfl⟩
  rintro _ ⟨j,F,hF,rfl⟩
  by_cases hj : j ≤ m
  · have hs : part P 1 j ≤ strip P (Algebra.adjoin ℝ (s : Set (Big P))) 1 := by
      rw [←hb j]
      apply Submodule.span_le.mpr
      intro G hG
      apply Algebra.subset_adjoin
      exact Finset.mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),Finset.mem_image.mpr ⟨G,hG,rfl⟩⟩
    exact hs hF
  have hi : (PowerSeries.coeff 1 (grades P)).coeff j = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hj)
  rw [Face.actual,Face.rank,Nat.cast_eq_zero] at hi
  haveI := part_finite P 1 j
  rw [Submodule.finrank_eq_zero.mp hi,Submodule.mem_bot] at hF
  rw [hF,map_zero]
  exact Subalgebra.zero_mem _

end RefereeAudit
