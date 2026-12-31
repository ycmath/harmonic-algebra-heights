import ConeData

/-! Support of actual polynomials, including cancellation in spans
and products and renaming along an embedding of coordinate sets. -/
noncomputable section
namespace Persist.Horizon.Audit.Cone.Atlas
open GeoJoin Harmonic MvPolynomial
open scoped Classical
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000

variable {ι κ : Type} [Fintype ι] [Fintype κ] {e : ι → ℕ} {J : Finset ι}
  {n m : ℕ} {f g : MvPolynomial ι ℝ}

lemma fits_span {s : Set (MvPolynomial ι ℝ)} (h : ∀ f ∈ s, Fits e J n f)
    (hf : f ∈ Submodule.span ℝ s) : Fits e J n f := by
  refine Submodule.span_induction (p := fun f _ => Fits e J n f)
    h ?_ ?_ ?_ hf
  · intro α hα
    exact (hα (coeff_zero _)).elim
  · intro u v _ _ hu hv α hα
    by_cases h : coeff α u = 0
    · rw [coeff_add,h,zero_add] at hα
      exact hv α hα
    exact hu α h
  · intro c u _ hu α hα
    apply hu
    intro he
    rw [coeff_smul,he,smul_zero] at hα
    contradiction

lemma weight_add (e : ι → ℕ) (α β : ι →₀ ℕ) :
    energy e (α+β) = energy e α + energy e β := by
  simp only [energy,Finsupp.add_apply,Nat.cast_add,add_div,Finset.sum_add_distrib]

lemma fits_product (hf : Fits e J n f) (hg : Fits e J m g) :
    Fits e J (n+m) (f*g) := by
  intro γ hγ
  obtain ⟨α,hα,β,hβ,rfl⟩ := Finset.mem_add.mp
    (MvPolynomial.support_mul f g (mem_support_iff.mpr hγ))
  obtain ⟨ha,ha'⟩ := hf α (mem_support_iff.mp hα)
  obtain ⟨hb,hb'⟩ := hg β (mem_support_iff.mp hβ)
  rw [weight_add,Nat.cast_add]
  refine ⟨add_le_add ha hb,?_⟩
  intro he i hi
  rw [Finsupp.add_apply,ha' (by linarith) i hi,hb' (by linarith) i hi,add_zero]

lemma weight_embed (v : ι ↪ κ) {E : κ → ℕ} (h : ∀ i, E (v i) = e i)
    (α : ι →₀ ℕ) : energy E (Finsupp.mapDomain v α) = energy e α := by
  unfold energy
  rw [←Finset.sum_subset (Finset.subset_univ (Finset.univ.map v)) (by
    intro j _ hj
    have h0 : j ∉ Set.range v := by
      rintro ⟨i,rfl⟩
      exact hj (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    rw [Finsupp.mapDomain_notin_range _ _ h0,Nat.cast_zero,zero_div])]
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.mapDomain_apply v.injective,h i]

lemma fits_rename (v : ι ↪ κ) {E : κ → ℕ} {B : Finset κ}
    (he : ∀ i, E (v i) = e i) (hb : ∀ i, v i ∈ B → i ∈ J)
    (hf : Fits e J n f) : Fits E B n (rename v f) := by
  intro β hβ
  obtain ⟨α,rfl,hα⟩ := coeff_rename_ne_zero v f β hβ
  rw [weight_embed v he]
  obtain ⟨ha,ha'⟩ := hf α hα
  refine ⟨ha,?_⟩
  intro hn j hj
  by_cases h : j ∈ Set.range v
  · obtain ⟨i,rfl⟩ := h
    rw [Finsupp.mapDomain_apply v.injective]
    exact ha' hn i (hb i hj)
  exact Finsupp.mapDomain_notin_range _ _ h

lemma fits_one_axis (i : ι) (he : e i = 2) (hi : i ∉ J) (k : ℕ) (hk : k ≤ 2) :
    Fits e J 1 ((X i : MvPolynomial ι ℝ)^k) := by
  intro α hα
  rw [coeff_X_pow] at hα
  have ha : Finsupp.single i k = α := by
    by_contra h
    exact hα (if_neg h)
  subst α
  refine ⟨?_,?_⟩
  · rw [energy,Finset.sum_eq_single i]
    · rw [Finsupp.single_eq_same,he]
      have h : (k:ℚ) ≤ 2 := by exact_mod_cast hk
      norm_num
      linarith
    · intro j _ h
      rw [Finsupp.single_eq_of_ne h,Nat.cast_zero,zero_div]
    simp
  intro _ j hj
  exact Finsupp.single_eq_of_ne (show j≠i from fun h => hi (h ▸ hj))

lemma zero_height {P : Body} {j : ℕ} {f : Form P}
    (e : P.A → ℕ) (J : Finset P.A) (hf : f ∈ part P 0 j) : Fits e J 0 f := by
  intro α hα
  rcases Nat.eq_zero_or_pos j with rfl|hj
  · have he := totalDegree_eq_zero_iff_eq_C.mp
      (Nat.eq_zero_of_le_zero (IsHomogeneous.totalDegree_le hf.1))
    by_cases ha : α=0
    · subst α
      simp [energy]
    rw [he,coeff_C] at hα
    simp [Ne.symm ha] at hα
  rw [Face.height_zero hj hf,coeff_zero] at hα
  contradiction

def point : Chart GeoJoin.pure 0 where
  e := fun _ => 1
  J := ∅
  pos := fun _ => Nat.one_pos
  count := rfl
  fit := by
    intro n j f _ α _
    change (∑ i : Empty, (α i : ℚ) / ↑(1:ℕ)) ≤ (n:ℚ) ∧ _
    simp
  present := by intro i; exact Empty.elim i
  shifts := by intro i; exact Empty.elim i

end Persist.Horizon.Audit.Cone.Atlas
