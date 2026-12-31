import UbCriterion
import UbSpan
import UcRow
import UiAdd
import UjCut

noncomputable section
namespace Persist.Harmonic.Stack
open GeoJoin MvPolynomial Face
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 250000

/- Harmonic parts for arbitrary finite subsets of an integer coordinate space.
   The same definition works on the closed and positive interior loci. -/
open _root_.Referee.Graded (hom grI top_mem hilbert_eq)
open Duality (pair pair_injective pair_surjective)
abbrev Cloud (σ : Type) := (σ → ℤ) → Prop
abbrev Mp (σ : Type) := MvPolynomial σ ℝ
def realAt {σ : Type} (x : σ → ℤ) := fun i => (x i:ℝ)
def loc {σ : Type} (S : Cloud σ) (x : Subtype S) := realAt x.val
variable {σ : Type} [Fintype σ]
def piece (S : Cloud σ) (j : ℕ) : Submodule ℝ (Mp σ) where
  carrier := {F | IsHomogeneous F j ∧ ∀ G : Mp σ, G.totalDegree ≤ j →
    (∀ x, S x → eval (realAt x) G = 0) → Moments.test G F=0}
  zero_mem' := ⟨isHomogeneous_zero ..,fun _ _ _ => map_zero _⟩
  add_mem' ha hb := ⟨ha.1.add hb.1,fun G hd hz => by
    rw [map_add,ha.2 G hd hz,hb.2 G hd hz,add_zero]⟩
  smul_mem' c _ ha := ⟨(homogeneousSubmodule σ ℝ j).smul_mem c ha.1,fun G hd hz => by
    rw [map_smul,ha.2 G hd hz,smul_zero]⟩

theorem piece_mem (S : Cloud σ) (j : ℕ) (F : Mp σ) :
    F ∈ piece S j ↔ Moments.Harm (loc S) j F := by
  constructor
  · intro h
    refine ⟨h.1,(_root_.Referee.Graded.pairing_iff _ _ (Moments.test_hom h.1)).mpr ?_⟩
    intro H hd hz
    rw [Moments.symmetric]
    exact h.2 H hd (fun x hx => hz ⟨x,hx⟩)
  intro h
  refine ⟨h.1,?_⟩
  intro G hd hz
  rw [Moments.symmetric]
  exact h.on_zero hd (fun i => hz _ i.property)

theorem piece_finite (S : Cloud σ) (j : ℕ) : FiniteDimensional ℝ (piece S j) := by
  haveI := hom_finite σ j
  have h : piece S j ≤ hom σ j := fun _ hf => hf.1
  exact FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

abbrev van (S : Cloud σ) (j : ℕ) := _root_.Referee.Graded.part (loc S) j
theorem part_dual (S : Cloud σ) (j : ℕ) (F : hom σ j) :
    pair σ j F ∈ (van S j).dualAnnihilator ↔ F.val ∈ piece S j := by
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro h
    refine ⟨F.property,?_⟩
    intro G hd hz
    let t : hom σ j := ⟨_,homogeneousComponent_mem j G⟩
    have ht : t ∈ van S j := top_mem hd (fun i => hz i.val i.property)
    have he := h t ht
    change Moments.test F.val (homogeneousComponent j G) = 0 at he
    rw [Moments.test_hom F.property,Moments.symmetric] at he
    exact he
  intro h G hg
  exact ((piece_mem _ _ _).mp h).2 G.val hg

theorem rank (P : Body) (S : Cloud P.A) [Finite (Subtype S)] (j : ℕ) :
    Module.finrank ℝ (piece S j) = rankJump P S j := by
  haveI := hom_finite P.A j
  have h : piece S j ≤ hom P.A j := fun _ hf => hf.1
  let φ : piece S j →ₗ[ℝ] (van S j).dualAnnihilator :=
    ((pair P.A j).comp (Submodule.inclusion h)).codRestrict _
      (fun F => (part_dual S j _).mpr F.property)
  have hb : Function.Bijective φ := by
    constructor
    · intro F G he
      exact Submodule.inclusion_injective h
        (pair_injective P.A j (congrArg Subtype.val he))
    intro L
    obtain ⟨F,hF⟩ := pair_surjective P.A j L.val
    have hf : F.val ∈ piece S j := (part_dual S j F).mp (hF.symm ▸ L.property)
    exact ⟨⟨F.val,hf⟩,Subtype.ext hF⟩
  have he := (LinearEquiv.ofBijective _ hb).finrank_eq
  have hq := (Subspace.quotEquivAnnihilator (van S j)).finrank_eq
  exact he.trans (hq.symm.trans (hilbert_eq (loc S) j))

end Persist.Harmonic.Stack
