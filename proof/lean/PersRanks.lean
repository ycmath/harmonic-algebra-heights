import PersBase

/-! Lattice slices and degree enumerators for arbitrary polytopes. -/
noncomputable section
namespace Persist
open GeoJoin Finset
open scoped Classical
set_option maxHeartbeats 1700000

def radius (P : Body) : ℕ := ∑ i, ∑ j, (P.mat i j).natAbs

theorem scene_bound (P : Body) (n : ℕ) (x : Scene P n) (j : P.A) :
    |x.val j| ≤ ((n*radius P : ℕ) : ℤ) := by
  obtain ⟨c,hc,hs,he⟩ := x.property
  have hj (i : P.V) : |node P i j| ≤ (radius P : ℝ) := by
    have ht : (P.mat i j).natAbs ≤ radius P :=
      (single_le_sum (f:=fun k => (P.mat i k).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
        (single_le_sum (f:=fun l => ∑ k, (P.mat l k).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i))
    simpa [node,Nat.cast_natAbs] using (Nat.cast_le (α:=ℝ)).mpr ht
  have hx : |(x.val j:ℝ)| ≤ ((n * radius P : ℕ) : ℝ) := by
    rw [he,Nat.cast_mul,←hs,sum_mul]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro i _
    rw [abs_mul,abs_of_nonneg (hc i)]
    exact mul_le_mul_of_nonneg_left (hj i) (hc i)
  exact_mod_cast hx

def toBox (P : Body) (n : ℕ) (x : Scene P n) (j : P.A) :
    ↥(Set.Icc (-((n*radius P:ℕ):ℤ)) ((n*radius P:ℕ):ℤ)) :=
  ⟨x.val j, abs_le.mp (scene_bound P n x j)⟩

theorem box_injective (P : Body) (n : ℕ) : Function.Injective (toBox P n) := by
  exact fun _ _ h => Subtype.ext <| funext fun j => congrArg Subtype.val (congrFun h j)

theorem scene_finite (P : Body) (n : ℕ) : Finite (Scene P n) :=
  Finite.of_injective _ (box_injective P n)

theorem rank_eq (P : Body) (n L : ℕ) :
    Module.finrank ℝ (realEvaluation P n L) = h P n L := by
  haveI := scene_finite P n
  have h := (ScalarExtension.splitValues P n L).finrank_eq
  rw [Module.finrank_prod, ← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex] at h
  unfold GeoJoin.h
  omega

theorem grade_eq (P : Body) (n L : ℕ) : realGrade P n L = ehr P n L := by
  simp only [realGrade,rank_eq,ehr]

open MvPolynomial in
theorem eval_top (P : Body) (n : ℕ) : ∃ d, degreeFiltration P n d = ⊤ := by
  haveI := scene_finite P n
  letI := Fintype.ofFinite (Scene P n)
  let v (i : Scene P n) (j : P.A) := (i.val j : ℂ)
  have sep (x y : Scene P n) : ∃ p : MvPolynomial P.A ℂ,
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
  let u (x : Scene P n) := ∏ y, r x y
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

theorem stage_le (P : Body) (n : ℕ) {i j : ℕ} (h : i ≤ j) :
    degreeFiltration P n i ≤ degreeFiltration P n j := by
  rintro f ⟨p,hp,hf⟩
  exact ⟨p,hp.trans h,hf⟩

theorem ehr_sum (P : Body) (n d : ℕ) : ∑ i ∈ range (d+1), ehr P n i = h P n d := by
  haveI := scene_finite P n
  induction d with
  | zero => simp [ehr]
  | succ d ih =>
    rw [sum_range_succ,ih,ehr,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]
    exact Nat.add_sub_of_le (Submodule.finrank_mono (stage_le _ _ (Nat.le_succ d)))

theorem finite_grade (P : Body) (n : ℕ) :
    ∃ d, (∑ i ∈ range (d+1), realGrade P n i) = Nat.card (Scene P n) ∧
      (∀ k, d < k → realGrade P n k = 0) := by
  haveI := scene_finite P n
  letI := Fintype.ofFinite (Scene P n)
  obtain ⟨d,hd⟩ := eval_top P n
  have hh {j : ℕ} (hj : d ≤ j) : h P n j = Nat.card (Scene P n) := by
    have hj' : degreeFiltration P n j = ⊤ :=
      top_unique (hd ▸ stage_le P n hj)
    rw [h,hj',finrank_top,Module.finrank_pi,Nat.card_eq_fintype_card]
  refine ⟨d,?_,?_⟩
  · simp_rw [grade_eq]
    exact (ehr_sum _ _ _).trans (hh le_rfl)
  · intro k hk
    rw [grade_eq,ehr,if_neg (show k≠0 by omega),hh (by omega),hh (by omega),Nat.sub_self]

theorem models_exist (P : Body) : ∃ E, Models P E := by
  choose d hd using finite_grade P
  refine ⟨PowerSeries.mk (fun n => ∑ i ∈ range (d n+1),
    Polynomial.monomial i (realGrade P n i : ℤ)), ?_⟩
  intro n L
  rw [PowerSeries.coeff_mk,Polynomial.finset_sum_coeff]
  by_cases h : L ≤ d n
  · simp [Polynomial.coeff_monomial,eq_comm,h]
  · simp [Polynomial.coeff_monomial,eq_comm,h,(hd n).2 L (by omega)]

theorem Models.unique {P : Body} {A B : Reeve.GradedSeries} (hA : Models P A) (hB : Models P B) :
    A = B := by
  exact PowerSeries.ext fun n => Polynomial.ext fun L => (hA n L).trans (hB n L).symm

end Persist
