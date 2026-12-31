import Decision

noncomputable section
open GeoJoin Persist Persist.Harmonic
open MvPolynomial
open scoped Classical
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 240000
namespace RefereeAudit
variable {P : Body} {n j N : ℕ}

/-- A generator of bounded height degree can be replaced by its finitely
    many actual bihomogeneous pieces. -/
lemma restrict_generator (X : Big P) (hx : X ∈ algebra P) (hn : X.natDegree < N) :
    X ∈ Algebra.adjoin ℝ (earlierPieces P N) := by
  have hd : X ∈ Moments.direct (coords P) := by rw [←direct_algebra];exact hx
  change X ∈ (Algebra.adjoin ℝ (earlierPieces P N)).toSubmodule
  rw [←Polynomial.sum_monomial_eq X]
  unfold Polynomial.sum
  apply Submodule.sum_mem
  intro m hm
  change Polynomial.monomial m (X.coeff m) ∈ (Algebra.adjoin ℝ (earlierPieces P N)).toSubmodule
  rw [←sum_homogeneousComponent (X.coeff m),map_sum]
  apply Submodule.sum_mem
  intro k _
  exact Algebra.subset_adjoin ⟨m,k,(Polynomial.le_natDegree_of_mem_supp _ hm).trans_lt hn,
    _,(part_iff _ _ _ _).mpr (Moments.orth_component (hd m) k),rfl⟩

/-- Propagate the condition at height N through a product. The case of
    one zero-height factor uses its grade-zero scalar, not positivity. -/
lemma product_constraint {m i : ℕ} {F G : Form P}
    (f : F ∈ part P n j) (g : G ∈ part P m i)
    (hF : n=N → F ∈ old P n j) (hG : m=N → G ∈ old P m i)
    (eq : n+m=N) : F*G ∈ old P (n+m) (j+i) := by
  by_cases hn : n=0
  · subst n
    by_cases hj : j=0
    · subst j
      have h := totalDegree_eq_zero_iff_eq_C.mp
        (Nat.eq_zero_of_le_zero (IsHomogeneous.totalDegree_le f.1))
      rw [zero_add,zero_add,h,←smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (hG (by omega))
    rw [Face.height_zero (by omega : 0<j) f,zero_mul]
    exact Submodule.zero_mem _
  by_cases hm : m=0
  · subst m
    by_cases hi : i=0
    · subst i
      have h := totalDegree_eq_zero_iff_eq_C.mp
        (Nat.eq_zero_of_le_zero (IsHomogeneous.totalDegree_le g.1))
      rw [add_zero,add_zero,h,mul_comm,←smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (hF (by omega))
    rw [Face.height_zero (by omega : 0 < i) g,mul_zero]
    exact Submodule.zero_mem _
  exact Submodule.subset_span ⟨n,m,j,i,by omega,by omega,rfl,rfl,F,f,G,g,rfl⟩

lemma word_constraint [Nonempty P.V] (hn : 0<N) {X : Big P}
    (hx : X ∈ Submonoid.closure (earlierPieces P N)) :
    ∃ (m i : ℕ) (F : Form P), F ∈ part P m i ∧ X = Polynomial.monomial m F ∧
      (m=N → F ∈ old P m i) := by
  induction hx using Submonoid.closure_induction with
  | mem X h =>
    obtain ⟨m,i,hm,F,hF,rfl⟩ := h
    exact ⟨m,i,F,hF,rfl,fun e => False.elim (hm.ne e)⟩
  | one => exact ⟨0,0,1,Harmonic.one_mem P 0,by simp,fun e => False.elim (hn.ne e)⟩
  | mul X Y _ _ x y =>
    obtain ⟨m,i,F,hF,rfl,f⟩ := x
    obtain ⟨k,r,G,hG,rfl,g⟩ := y
    exact ⟨m+k,i+r,F*G,part_mul hF hG,Polynomial.monomial_mul_monomial ..,
      product_constraint hF hG f g⟩

lemma project_earlier [Nonempty P.V] (hn : 0<N) {F : Form P} (hf : F ∈ part P N j)
    (hx : Polynomial.monomial N F ∈ Algebra.adjoin ℝ (earlierPieces P N)) : F ∈ old P N j := by
  have h {X : Big P} (hm : X ∈ (Algebra.adjoin ℝ (earlierPieces P N)).toSubmodule) :
      homogeneousComponent j (X.coeff N) ∈ old P N j := by
    rw [Algebra.adjoin_eq_span] at hm
    refine Submodule.span_induction
      (p:=fun Y _ => homogeneousComponent j (Y.coeff N) ∈ old P N j) ?_ ?_ ?_ ?_ hm
    · intro Y hY
      obtain ⟨m,i,G,hG,rfl,g⟩ := word_constraint hn hY
      rw [Polynomial.coeff_monomial]
      split
      · rename_i he
        subst m
        rw [homogeneousComponent_of_mem (part_le P N i hG)]
        split
        · rename_i eq
          subst i
          exact g rfl
        exact Submodule.zero_mem _
      rw [map_zero]
      exact Submodule.zero_mem _
    · change homogeneousComponent j ((0 : Big P).coeff N) ∈ old P N j
      rw [Polynomial.coeff_zero,map_zero]
      exact Submodule.zero_mem _
    · intro X Y _ _ hx hy
      rw [Polynomial.coeff_add,map_add]
      exact Submodule.add_mem _ hx hy
    intro c Y _ hy
    rw [Polynomial.coeff_smul,map_smul]
    exact Submodule.smul_mem _ _ hy
  have e := h (X:=Polynomial.monomial N F) hx
  rwa [Polynomial.coeff_monomial_same,homogeneousComponent_of_mem (part_le P N j hf),
    if_pos rfl] at e

/-- The generators in the finite-set hypothesis need not be homogeneous. -/
theorem fg_bounds [Nonempty P.V] (h : (algebra P).FG) :
    ∃ B, ∀ N j : ℕ, B < N → genCount P N j = 0 := by
  obtain ⟨s,hs⟩ := h
  refine ⟨s.sup Polynomial.natDegree,?_⟩
  intro N j hn
  have hu : algebra P ≤ Algebra.adjoin ℝ (earlierPieces P N) := by
    rw [←hs]
    apply Algebra.adjoin_le
    intro U hU
    have hm : U ∈ algebra P := by rw [←hs];exact Algebra.subset_adjoin hU
    exact restrict_generator U hm ((Finset.le_sup (s:=s) (f:=Polynomial.natDegree) hU).trans_lt hn)
  have e : part P N j = old P N j := by
    refine le_antisymm ?_ (old_le ..)
    intro F hf
    exact project_earlier (by omega) hf (hu (Algebra.subset_adjoin ⟨N,j,F,hf,rfl⟩))
  have ht := genCount_add P N j
  rw [e] at ht
  omega

end RefereeAudit
