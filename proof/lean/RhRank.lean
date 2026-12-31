import RhProduct
import Mathlib.RingTheory.MvPolynomial.Basic

/-! The factorial pairing identifies every homogeneous harmonic piece
with the dual annihilator of the corresponding leading ideal. Its actual
real dimension is the prescribed evaluation rank jump, including grade
zero and lower-dimensional configurations. -/
noncomputable section
namespace Persist.Harmonic
open GeoJoin MvPolynomial
open _root_.Referee.Graded (hom grI top_mem hilbert_eq)
open scoped Classical
set_option maxHeartbeats 2250000

theorem hom_finite (σ : Type) [Finite σ] (j : ℕ) : FiniteDimensional ℝ (hom σ j) := by
  have hl : hom σ j ≤ restrictTotalDegree σ ℝ j :=
    fun p hp => (mem_restrictTotalDegree _ _ _).mpr (IsHomogeneous.totalDegree_le hp)
  exact FiniteDimensional.of_injective (Submodule.inclusion hl) (Submodule.inclusion_injective hl)

theorem part_le (P : Body) (n j : ℕ) : part P n j ≤ hom P.A j :=
  fun _ h => h.1

theorem part_finite (P : Body) (n j : ℕ) : FiniteDimensional ℝ (part P n j) := by
  haveI := hom_finite P.A j
  exact FiniteDimensional.of_injective (Submodule.inclusion (part_le P n j))
    (Submodule.inclusion_injective (part_le P n j))

namespace Duality

def pair (σ : Type) [Fintype σ] (j : ℕ) :
    hom σ j →ₗ[ℝ] Module.Dual ℝ (hom σ j) where
  toFun F := (Moments.test F.val).domRestrict (hom σ j)
  map_add' F G := by
    apply LinearMap.ext
    intro H
    change Moments.test (F.val+G.val) H.val = Moments.test F.val H.val + Moments.test G.val H.val
    rw [Moments.symmetric,map_add,Moments.symmetric F.val,Moments.symmetric G.val]
  map_smul' c F := by
    apply LinearMap.ext
    intro H
    change Moments.test (c • F.val) H.val = c • Moments.test F.val H.val
    rw [Moments.symmetric,map_smul,Moments.symmetric F.val]

theorem pair_injective (σ : Type) [Fintype σ] (j : ℕ) : Function.Injective (pair σ j) := by
  intro F G he
  apply Subtype.ext
  apply MvPolynomial.ext
  intro a
  by_cases ha : a.degree = j
  · let t : hom σ j := ⟨monomial a 1,isHomogeneous_monomial _ ha⟩
    have ht := DFunLike.congr_fun he t
    change Moments.test F.val (monomial a 1) = Moments.test G.val (monomial a 1) at ht
    rw [Moments.test_monomial,Moments.test_monomial] at ht
    have hf : Moments.fac a ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (a i).factorial_pos.ne'
    exact mul_left_cancel₀ hf ht
  rw [IsHomogeneous.coeff_eq_zero F.property ha,IsHomogeneous.coeff_eq_zero G.property ha]

theorem pair_surjective (σ : Type) [Fintype σ] (j : ℕ) : Function.Surjective (pair σ j) := by
  haveI := hom_finite σ j
  let e := (Module.Basis.ofVectorSpace ℝ (hom σ j)).toDualEquiv
  haveI : FiniteDimensional ℝ (Module.Dual ℝ (hom σ j)) :=
    FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.finrank_eq).mp
    (pair_injective σ j)

abbrev vanishing (P : Body) (n j : ℕ) := _root_.Referee.Graded.part (coords P n) j

theorem pair_mem (P : Body) (n j : ℕ) (F : hom P.A j) :
    pair P.A j F ∈ (vanishing P n j).dualAnnihilator ↔ F.val ∈ part P n j := by
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro h
    refine ⟨F.property,?_⟩
    intro G hd hz
    let t : hom P.A j := ⟨_,homogeneousComponent_mem j G⟩
    have ht : t ∈ vanishing P n j := top_mem hd (fun i => hz i.val i.property)
    have he := h t ht
    change Moments.test F.val (homogeneousComponent j G) = 0 at he
    rw [Moments.test_hom F.property,Moments.symmetric] at he
    exact he
  intro h G hg
  exact ((part_iff P n j F.val).mp h).2 G.val hg

def restrict (P : Body) (n j : ℕ) :
    part P n j →ₗ[ℝ] (vanishing P n j).dualAnnihilator :=
  ((pair P.A j).comp (Submodule.inclusion (part_le P n j))).codRestrict _
    (fun F => (pair_mem P n j _).mpr F.property)

theorem restrict_bijective (P : Body) (n j : ℕ) : Function.Bijective (restrict P n j) := by
  constructor
  · intro F G he
    exact Submodule.inclusion_injective (part_le P n j)
      (pair_injective P.A j (congrArg Subtype.val he))
  intro L
  obtain ⟨F,hF⟩ := pair_surjective P.A j L.val
  have hf : F.val ∈ part P n j := (pair_mem P n j F).mp (hF.symm ▸ L.property)
  exact ⟨⟨F.val,hf⟩,Subtype.ext hF⟩

end Duality

/-- No independence or spanning hypothesis on generators enters the rank equality. -/
theorem part_rank (P : Body) (n j : ℕ) :
    Module.finrank ℝ (part P n j) = rankJump P (inside P n) j := by
  haveI := scene_finite P n
  haveI := hom_finite P.A j
  have he := (LinearEquiv.ofBijective _ (Duality.restrict_bijective P n j)).finrank_eq
  have hq := (Subspace.quotEquivAnnihilator (Duality.vanishing P n j)).finrank_eq
  exact he.trans (hq.symm.trans (hilbert_eq (coords P n) j))

end Persist.Harmonic
