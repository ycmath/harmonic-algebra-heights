import PersRanks

/-!
A lattice bijection whose two coordinate maps are affine acts by
isomorphisms of the evaluation filtration. We only need its restriction
to each dilate; the constant terms are allowed to depend on that dilate.
-/
noncomputable section
namespace Persist.Join
open GeoJoin MvPolynomial Finset
open scoped Classical
set_option maxHeartbeats 1600000

variable {P Q : Body} {n d : ℕ}

def AffCoords {S T : Type} (f : (S → ℤ) → (T → ℤ)) : Prop :=
  ∀ j, ∃ F : MvPolynomial S ℂ, F.totalDegree ≤ 1 ∧
    ∀ x : S → ℤ, eval (fun k => (x k : ℂ)) F = (f x j : ℂ)

def Maps (P Q : Body) (n : ℕ) (f : Pt P → Pt Q) : Prop :=
  ∀ x, inside P n x → inside Q n (f x)

theorem pull_stage {f : Pt P → Pt Q} (hf : Maps P Q n f) (hc : AffCoords f)
    {u : Scene Q n → ℂ} (hu : u ∈ degreeFiltration Q n d) :
    (fun i : Scene P n => u ⟨f i.val,hf i.val i.property⟩) ∈ degreeFiltration P n d := by
  choose p hp he using hc
  obtain ⟨F,hF,hv⟩ := hu
  refine ⟨∑ m ∈ F.support, C (coeff m F) * ∏ j, p j ^ m j, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro m hm
    have hd := (le_totalDegree hm).trans hF
    rw [Finsupp.sum_fintype _ _ (by simp)] at hd
    refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_C,zero_add]
    refine (totalDegree_finset_prod ..).trans ((sum_le_sum ?_).trans hd)
    intro j _
    exact (totalDegree_pow ..).trans ((Nat.mul_le_mul_left _ (hp j)).trans_eq (Nat.mul_one _))
  intro i
  dsimp only
  rw [←hv,eval_eq' _ F,map_sum]

  simp only [map_mul,eval_C,map_prod,map_pow,he]

theorem rank_pull {f : Pt P → Pt Q} {g : Pt Q → Pt P}
    (hf : Maps P Q n f) (hg : Maps Q P n g) (hc : AffCoords f)
    (hi : Function.RightInverse g f) (d : ℕ) : h Q n d ≤ h P n d := by
  haveI := scene_finite P n
  let L : degreeFiltration Q n d →ₗ[ℂ] degreeFiltration P n d :=
    { toFun := fun u => ⟨_,pull_stage hf hc u.property⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply LinearMap.finrank_le_finrank_of_injective (f := L)
  intro u v he
  apply Subtype.ext
  funext i
  let j : Scene P n := ⟨g i.val,hg _ i.property⟩
  have h' := congrFun (congrArg Subtype.val he) j
  have hz : (⟨f j.val,hf _ j.property⟩ : Scene Q n) = i := Subtype.ext (hi i.val)
  change u.val ⟨f j.val,hf _ j.property⟩ = v.val ⟨f j.val,hf _ j.property⟩ at h'
  rwa [hz] at h'

theorem transport {E : Reeve.GradedSeries} (hE : Models P E)
    (move : ∀ n, ∃ (f : Pt P → Pt Q) (g : Pt Q → Pt P),
      Maps P Q n f ∧ Maps Q P n g ∧ AffCoords f ∧ AffCoords g ∧
      Function.LeftInverse g f ∧ Function.RightInverse g f) : Models Q E := by
  intro n d
  obtain ⟨f,g,hf,hg,cf,cg,hl,hr⟩ := move n
  have he (k : ℕ) : h P n k = h Q n k :=
    le_antisymm (rank_pull hg hf cg hl k) (rank_pull hf hg cf hr k)
  rw [hE,grade_eq,grade_eq]
  simp only [ehr,he]

variable {S T : Type}

def offset (a : S → ℤ) (n : ℕ) (x : S → ℤ) : S → ℤ :=
  fun j => x j + n * a j

theorem offset_coords (a : S → ℤ) (n : ℕ) : AffCoords (offset a n) := by
  intro j
  refine ⟨X j + C ((n:ℂ) * a j), (totalDegree_add ..).trans (by rw [totalDegree_X,totalDegree_C]; decide),?_⟩
  intro x
  simp [offset]

theorem offset_inverse (a : S → ℤ) (n : ℕ) : Function.LeftInverse (offset (-a) n) (offset a n) := by
  intro x
  funext j
  simp [offset]

def shifted (P : Body) (a : Pt P) : Body where
  A := P.A
  V := P.V
  mat i := P.mat i + a

theorem shift_map (P : Body) (a : Pt P) (n : ℕ) :
    Maps P (shifted P a) n (offset a n) := by
  rintro x ⟨u,hu,hs,he⟩
  refine ⟨u,hu,hs,?_⟩
  intro j
  simp only [offset, Int.cast_add, Int.cast_mul, Int.cast_natCast,he,node,shifted,
    Pi.add_apply,mul_add,sum_add_distrib,← sum_mul,hs]

theorem unshift_map (P : Body) (a : Pt P) (n : ℕ) :
    Maps (shifted P a) P n (offset (-a) n) := by
  rintro x ⟨u,hu,hs,he⟩
  refine ⟨u,hu,hs,?_⟩
  intro j
  change P.V → ℝ at u
  have hh := he j
  change ∑ i : P.V, u i = (n:ℝ) at hs
  simp only [node,shifted,Pi.add_apply,Int.cast_add,mul_add,sum_add_distrib,← sum_mul,hs] at hh
  simp [offset,hh,node]

theorem models_shift {E : Reeve.GradedSeries} (hE : Models P E) (a : Pt P) :
    Models (shifted P a) E := by
  apply transport hE
  intro n
  refine ⟨offset a n, offset (-a) n, shift_map P a n, unshift_map P a n,
    offset_coords a n,offset_coords (-a) n,offset_inverse a n,?_⟩
  simpa only [neg_neg] using offset_inverse (-a) n

end Persist.Join
