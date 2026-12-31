import RaBase

/-! Scalar extension and interpolation for *arbitrary* finite lattice loci.
This extends the proofs of JoinReal and PersRanks to filtered subspaces on
a predicate S. In particular the locus may be empty at the earliest heights.
-/
noncomputable section
namespace Persist.Growth.Fiber
open GeoJoin Finset MvPolynomial
open scoped Classical
set_option maxHeartbeats 1800000

def stage (P : Body) (S : Pt P → Prop) (l : ℕ) : Submodule ℂ (Subtype S → ℂ) where
  carrier := {f | ∃ M : MvPolynomial P.A ℂ, M.totalDegree ≤ l ∧
      ∀ i : Subtype S, MvPolynomial.eval (fun j => (i.val j:ℂ)) M = f i}
  zero_mem' := ⟨0,by simp,by simp⟩
  add_mem' := by
    rintro f g ⟨X,hX,hf⟩ ⟨Y,hY,hg⟩
    refine ⟨X+Y,(MvPolynomial.totalDegree_add ..).trans (max_le hX hY),?_⟩
    intro a;rw [map_add,hf,hg];rfl
  smul_mem' := by
    rintro r f ⟨X,hX,hf⟩
    refine ⟨MvPolynomial.C r*X,(MvPolynomial.totalDegree_mul ..).trans ?_,?_⟩
    · simpa using hX
    intro a;rw [map_mul,MvPolynomial.eval_C,hf];rfl

variable {Z : Body} {S : Pt Z → Prop} {L : ℕ}

theorem include_real {f : Subtype S → ℝ} (h : f ∈ evalOn Z S L) :
    (fun i => (f i : ℂ)) ∈ stage Z S L := by
  obtain ⟨P,hP,hf⟩ := h
  refine ⟨MvPolynomial.map Complex.ofRealHom P, ?_, ?_⟩
  · exact (show (MvPolynomial.map Complex.ofRealHom P).totalDegree ≤ P.totalDegree from
      Finset.sup_mono (support_map_subset _ P)).trans hP
  intro i
  have he := MvPolynomial.map_eval Complex.ofRealHom (fun j => (i.val j : ℝ)) P
  rw [hf] at he
  simpa only [Function.comp_def,Complex.ofRealHom_eq_coe,Complex.ofReal_intCast] using he.symm

/-- At integer inputs a real-linear functional on the coefficients acts
on the value of the polynomial by the same functional. -/
theorem component {f : Subtype S → ℂ} (h : f ∈ stage Z S L) (l : ℂ →ₗ[ℝ] ℝ) :
    (fun i => l (f i)) ∈ evalOn Z S L := by
  obtain ⟨P,hP,hf⟩ := h
  refine ⟨∑ m ∈ P.support, C (l (coeff m P)) * ∏ j, X j ^ m j, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro m hm
    have hd := (le_totalDegree hm).trans hP
    rw [Finsupp.sum_fintype _ _ (by simp)] at hd
    refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_C,zero_add]
    refine (totalDegree_finset_prod ..).trans ?_
    simpa only [totalDegree_X_pow] using hd
  intro i
  change _ = l (f i)
  rw [←hf,eval_eq' _ P,map_sum,map_sum]
  apply sum_congr rfl
  intro m _
  simp only [map_mul,eval_C,map_prod,map_pow,eval_X]
  have he : (∏ j, (i.val j : ℂ)^m j) = ((∏ j, (i.val j : ℝ)^m j : ℝ) : ℂ) := by
    simp only [Complex.ofReal_prod,Complex.ofReal_pow,Complex.ofReal_intCast]
  rw [he,mul_comm (coeff m P),←Complex.real_smul,map_smul,smul_eq_mul,mul_comm]

def splitValues (Z : Body) (S : Pt Z → Prop) (L : ℕ) : (stage Z S L) ≃ₗ[ℝ] (evalOn Z S L × evalOn Z S L) where
  toFun f := (⟨fun i => (f.val i).re, component f.property Complex.reLm⟩,
              ⟨fun i => (f.val i).im, component f.property Complex.imLm⟩)
  invFun f := ⟨fun i => (f.1.val i : ℂ) + (f.2.val i : ℂ)*Complex.I, by
    convert (stage Z S L).add_mem (include_real f.1.property)
      ((stage Z S L).smul_mem Complex.I (include_real f.2.property)) using 1
    funext i
    exact congrArg (fun z : ℂ => (f.1.val i : ℂ) + z) (mul_comm (f.2.val i : ℂ) Complex.I)⟩
  left_inv f := Subtype.ext (funext fun i => Complex.re_add_im (f.val i))
  right_inv f := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      simp
    · apply Subtype.ext
      funext i
      simp
  map_add' f g := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      simp
    · apply Subtype.ext
      funext i
      simp
  map_smul' r f := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      simp [Complex.real_smul]
    · apply Subtype.ext
      funext i
      simp [Complex.real_smul]

theorem rank_eq (P : Body) (S : Pt P → Prop) [Finite (Subtype S)] (L : ℕ) :
    Module.finrank ℝ (evalOn P S L) = Module.finrank ℂ (stage P S L) := by
  have h := (splitValues P S L).finrank_eq
  rw [Module.finrank_prod, ← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex] at h
  omega

theorem eval_top (P : Body) (S : Pt P → Prop) [Finite (Subtype S)] : ∃ d, stage P S d = ⊤ := by
  letI := Fintype.ofFinite (Subtype S)
  let v (i : Subtype S) (j : P.A) := (i.val j : ℂ)
  have sep (x y : Subtype S) : ∃ p : MvPolynomial P.A ℂ,
      eval (v x) p = 1 ∧ (y ≠ x → eval (v y) p = 0) := by
    by_cases he : y=x
    · exact ⟨1,map_one _,fun h => (h he).elim⟩
    have : ∃ j, v x j ≠ v y j := by
      by_contra! hx
      apply he
      apply Subtype.ext
      funext j
      exact_mod_cast (show (y.val j : ℂ) = (x.val j:ℂ) from (hx j).symm)
    obtain ⟨j,hj⟩ := this
    refine ⟨(X j - C (v y j)) * C ((v x j - v y j)⁻¹),?_,?_⟩
    · simp [sub_ne_zero.mpr hj]
    · simp
  choose r hr using sep
  let u (x : Subtype S) := ∏ y, r x y
  refine ⟨univ.sup (fun x => (u x).totalDegree), top_unique ?_⟩
  intro f _
  refine ⟨∑ x, C (f x) * u x,?_,?_⟩
  · refine totalDegree_finsetSum_le fun i hi => (totalDegree_mul ..).trans ?_
    rw [totalDegree_C,zero_add]
    exact le_sup (f:=fun j => (u j).totalDegree) hi
  intro i
  change eval (v i) _ = _
  rw [map_sum,sum_eq_single i]
  · rw [map_mul,eval_C]
    have hi : eval (v i) (u i) = 1 := by
      rw [show u i=∏ y, r i y from rfl,map_prod]
      exact prod_eq_one (fun k _ => (hr i k).1)
    rw [hi,mul_one]
  · intro j _ hji
    rw [map_mul,show u j=∏ y, r j y from rfl,map_prod,prod_eq_zero (mem_univ i) ((hr j i).2 hji.symm),mul_zero]
  · simp

end Persist.Growth.Fiber
