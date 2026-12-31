import NoethMap

/-! Two facts about the ambient polynomial algebra. The first only
requires integrality of the specified powers. The second requires that
the powers actually belong to the intermediate algebra. -/
noncomputable section
namespace Persist.Horizon.Audit.Cone.Frame
open MvPolynomial
open scoped Classical
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000

variable {ι : Type}

lemma integral_member (S : Subalgebra ℝ (Ambient ι)) {x : Ambient ι} (hx : x ∈ S) :
    IsIntegral S x :=
  isIntegral_algebraMap (x := (⟨x,hx⟩ : S)) (A := Ambient ι)

theorem integral_variables (S : Subalgebra ℝ (Ambient ι))
    (e : ι → ℕ) (h : ∀ i, 0 < e i)
    (hp : ∀ i, IsIntegral S ((X i : Ambient ι)^(e i))) :
    Algebra.IsIntegral S (Ambient ι) := by
  constructor
  intro z
  induction z using MvPolynomial.induction_on with
  | C x => exact integral_member S (S.algebraMap_mem x)
  | add f g f' g' => exact f'.add g'
  | mul_X f i f' => exact f'.mul (IsIntegral.of_pow (h i) (hp i))

theorem size_variables {κ : Type} [Fintype ι] [Fintype κ] (u : κ → Ambient ι)
    (e : ι → ℕ) (h : ∀ i, 0 < e i)
    (hp : ∀ i, IsIntegral (Algebra.adjoin ℝ (Set.range u)) ((X i : Ambient ι)^(e i))) :
    Fintype.card ι ≤ Fintype.card κ := by
  letI := integral_variables _ e h hp
  letI := Algebra.IsIntegral.isAlgebraic (R := ↥(Algebra.adjoin ℝ (Set.range u))) (A := Ambient ι)
  have z := (Algebra.IsAlgebraic.trdeg_le_cardinalMk ℝ (Set.range u)).trans
    (Cardinal.mk_range_le (f := u))
  rw [MvPolynomial.trdeg_of_isDomain,Cardinal.lift_id,Cardinal.mk_fintype,Cardinal.mk_fintype] at z
  exact_mod_cast z

theorem noetherian_from_powers [Fintype ι]
    (S : Subalgebra ℝ (Ambient ι)) (e : ι → ℕ) (h : ∀ i, 0 < e i)
    (hp : ∀ i, (X i : Ambient ι)^(e i) ∈ S) :
    IsNoetherianRing S := by
  let u : ι → Ambient ι := fun i => X i ^ e i
  let T := Algebra.adjoin ℝ (Set.range u)
  have hT : T ≤ S := Algebra.adjoin_le (by rintro _ ⟨i,rfl⟩; exact hp i)
  letI : IsNoetherianRing T := isNoetherianRing_of_fg
    (Subalgebra.fg_def.mpr ⟨Set.range u,Set.finite_range u,rfl⟩)
  letI : Algebra.IsIntegral T (Ambient ι) :=
    integral_variables T e h (fun i => integral_member T
      (Algebra.subset_adjoin (Set.mem_range_self (f := u) i)))
  letI : Algebra.FiniteType T (Ambient ι) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℝ T (Ambient ι)
  letI : Module.Finite T (Ambient ι) := Algebra.IsIntegral.finite
  let U : Subalgebra T (Ambient ι) :=
    { S with algebraMap_mem' := fun x => hT x.property }
  have hU : U.toSubmodule.FG := IsNoetherian.noetherian U.toSubmodule
  exact isNoetherianRing_of_fg (S := U) (Subalgebra.fg_of_fg_toSubmodule hU)

end Persist.Horizon.Audit.Cone.Frame
