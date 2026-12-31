import RwCount

/-! Keep a basis of each successive quotient of homogeneous harmonic
forms. Representatives themselves, without the formal height variable,
remain independent across all degrees and all birth heights. -/
noncomputable section
namespace Persist.Harmonic.Flag
open GeoJoin MvPolynomial Finset
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

def births (P : Body) (n j : ℕ) : ℕ :=
  Module.finrank ℝ (part P n j) -
    if n=0 then 0 else Module.finrank ℝ (part P (n-1) j)

def previous (P : Body) (n j : ℕ) : Submodule ℝ (Form P) :=
  if n=0 then ⊥ else part P (n-1) j

theorem mono (P : Body) [Nonempty P.V] (j : ℕ) {n m : ℕ} (h : n ≤ m) :
    part P n j ≤ part P m j := by
  intro F hF
  have h' := part_mul hF (one_mem P (m-n))
  simpa only [mul_one,Nat.add_sub_of_le h,add_zero] using h'

lemma earlier (P : Body) [Nonempty P.V] (j : ℕ) {n m : ℕ} (h : n < m) :
    part P n j ≤ previous P m j := by
  rw [previous,if_neg (by omega)]
  exact mono P j (by omega)

lemma previous_le (P : Body) [Nonempty P.V] (n j : ℕ) :
    previous P n j ≤ part P n j := by
  unfold previous
  split
  · exact bot_le
  exact mono P j (Nat.sub_le _ _)

lemma previous_rank (P : Body) (n j : ℕ) :
    Module.finrank ℝ (previous P n j) =
      if n=0 then 0 else Module.finrank ℝ (part P (n-1) j) := by
  by_cases h : n=0
  · have he : previous P n j = ⊥ := if_pos h
    rw [he,if_pos h,finrank_bot]
  have he : previous P n j = part P (n-1) j := if_neg h
  rw [he,if_neg h]

theorem births_eq (P : Body) [Nonempty P.V] (n j : ℕ) :
    (births P n j : ℤ) = (Module.finrank ℝ (part P n j) : ℤ) -
      if n=0 then 0 else (Module.finrank ℝ (part P (n-1) j) : ℤ) := by
  haveI := part_finite P n j
  have h := Submodule.finrank_mono (previous_le P n j)
  rw [previous_rank] at h
  unfold births
  split_ifs at h ⊢ <;> omega

abbrev oldPart (P : Body) (n j : ℕ) := (previous P n j).submoduleOf (part P n j)
abbrev layer (P : Body) (n j : ℕ) := ↥(part P n j) ⧸ oldPart P n j

lemma layer_rank (P : Body) [Nonempty P.V] (n j : ℕ) :
    Module.finrank ℝ (layer P n j) = births P n j := by
  haveI := part_finite P n j
  have h := (oldPart P n j).finrank_quotient_add_finrank
  have he : Module.finrank ℝ (oldPart P n j) = Module.finrank ℝ (previous P n j) :=
    (Submodule.submoduleOfEquivOfLe (previous_le P n j)).finrank_eq
  rw [he,previous_rank] at h
  unfold births layer
  omega

def base (P : Body) [Nonempty P.V] (n j : ℕ) :
    Module.Basis (Fin (births P n j)) ℝ (layer P n j) := by
  haveI := part_finite P n j
  exact Module.finBasisOfFinrankEq ℝ _ (layer_rank P n j)

def lift (P : Body) [Nonempty P.V] (n j : ℕ) (x : Fin (births P n j)) : part P n j :=
  ((oldPart P n j).mkQ_surjective (base P n j x)).choose

lemma lift_eq (P : Body) [Nonempty P.V] (n j : ℕ) (x : Fin (births P n j)) :
    (oldPart P n j).mkQ (lift P n j x) = base P n j x :=
  ((oldPart P n j).mkQ_surjective (base P n j x)).choose_spec

def f (P : Body) [Nonempty P.V] (n j : ℕ) (x : Fin (births P n j)) : Form P :=
  (lift P n j x).val

theorem f_mem (P : Body) [Nonempty P.V] (n j : ℕ) (x : Fin (births P n j)) :
    f P n j x ∈ part P n j := (lift P n j x).property

lemma read (P : Body) [Nonempty P.V] (n j : ℕ) (x : Fin (births P n j)) :
    ∃ L : Form P →ₗ[ℝ] ℝ, (∀ F ∈ previous P n j, L F = 0) ∧
      ∀ y : Fin (births P n j), L (f P n j y) = if y=x then 1 else 0 := by
  let T := ((base P n j).coord x).comp (oldPart P n j).mkQ
  obtain ⟨L,hL⟩ := T.exists_extend
  refine ⟨L,?_,?_⟩
  · intro F hF
    let u : part P n j := ⟨F,previous_le P n j hF⟩
    have hu : (oldPart P n j).mkQ u = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (show u ∈ oldPart P n j from hF)
    change (L.comp (part P n j).subtype) u = _
    rw [hL]
    change ((base P n j).coord x) ((oldPart P n j).mkQ u) = 0
    rw [hu,map_zero]
  intro y
  change (L.comp (part P n j).subtype) (lift P n j y) = _
  rw [hL]
  change ((base P n j).coord x) ((oldPart P n j).mkQ (lift P n j y)) = _
  rw [lift_eq,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]

abbrev Index (P : Body) := Σ n : ℕ, Σ j : ℕ, Fin (births P n j)

lemma separate (P : Body) [Nonempty P.V] (t : Index P) :
    ∃ L : Form P →ₗ[ℝ] ℝ, ∀ s : Index P, s.1 ≤ t.1 →
      L (f P s.1 s.2.1 s.2.2) = if s=t then 1 else 0 := by
  rcases t with ⟨n,j,x⟩
  obtain ⟨L,he,hs⟩ := read P n j x
  refine ⟨L.comp (homogeneousComponent j),?_⟩
  rintro ⟨m,k,y⟩ hm
  change m ≤ n at hm
  change L (homogeneousComponent j (f P m k y)) =
    if (⟨m,k,y⟩ : Index P)=⟨n,j,x⟩ then 1 else 0
  have hh : f P m k y ∈ homogeneousSubmodule P.A ℝ k := (f_mem P m k y).1
  rw [homogeneousComponent_of_mem hh]
  by_cases hk : j=k
  · subst k
    rw [if_pos rfl]
    rcases hm.eq_or_lt with h|h
    · subst m
      rw [hs]
      simp
    have ne : (⟨m,j,y⟩ : Index P) ≠ ⟨n,j,x⟩ :=
      fun e => h.ne (congrArg (fun z : Index P => z.1) e)
    rw [if_neg ne]
    exact he _ (earlier P j h (f_mem P m j y))
  have ne : (⟨m,k,y⟩ : Index P) ≠ ⟨n,j,x⟩ :=
    fun e => hk (congrArg (fun z : Index P => z.2.1) e.symm)
  rw [if_neg hk,if_neg ne,map_zero]

theorem indep (P : Body) [Nonempty P.V] :
    LinearIndependent ℝ
      (fun t : Σ n : ℕ, Σ j : ℕ, Fin (births P n j) => f P t.1 t.2.1 t.2.2) := by
  rw [linearIndependent_iff']
  intro s c h i hi
  by_contra hn
  let u := s.filter fun t => c t ≠ 0
  obtain ⟨t,ht,hmax⟩ := u.exists_max_image (fun y : Index P => y.1)
    ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩
  obtain ⟨ht',hc⟩ := mem_filter.mp ht
  obtain ⟨L,hL⟩ := separate P t
  have hv := congrArg L h
  rw [map_sum,map_zero,sum_eq_single_of_mem t ht'] at hv
  · rw [map_smul,hL t le_rfl,if_pos rfl,smul_eq_mul,mul_one] at hv
    exact hc hv
  intro y hy hy'
  by_cases hz : c y=0
  · rw [hz,zero_smul,map_zero]
  rw [map_smul,hL y (hmax y (mem_filter.mpr ⟨hy,hz⟩)),if_neg hy',smul_zero]

end Persist.Harmonic.Flag
