import ConeFrame

/-! Fractions are mapped to the ambient fraction field first.
The almost-integral condition then gives an honest polynomial on each
generator, and on the whole generated algebra. No denominators need to
be evaluated on the collapsed face. -/
noncomputable section
namespace Persist.Horizon.Audit.Cone
open MvPolynomial
open scoped Classical nonZeroDivisors
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000

namespace Frame
variable {A : Type} [CommRing A] [IsDomain A] [Algebra ℝ A]
variable {ι : Type} [Fintype ι] {a r : ℕ} (p : Frame A ι a)

abbrev Ambient (ι : Type) := MvPolynomial ι ℝ
abbrev generated (F : Fin r → FractionRing A) := Algebra.adjoin A (Set.range F)
abbrev inc (ι : Type) := algebraMap (Ambient ι) (FractionRing (Ambient ι))

def enter : FractionRing A →+* FractionRing (Ambient ι) :=
  IsFractionRing.lift (g := (inc ι).comp p.φ.toRingHom)
    ((IsFractionRing.injective _ _).comp p.inj)

theorem enter_base (b : A) :
    p.enter (algebraMap A (FractionRing A) b) = inc ι (p.φ b) := by
  rw [enter, IsFractionRing.lift_algebraMap]
  rfl

theorem poly_image {x : FractionRing A} (h : IsAlmostIntegral A x) :
    ∃ g : Ambient ι, inc ι g = p.enter x := by
  apply IsIntegrallyClosed.algebraMap_eq_of_integral
  apply IsAlmostIntegral.isIntegral
  obtain ⟨b,hb,w⟩ := h
  have nz : p.φ b ≠ 0 := (map_ne_zero_iff p.φ p.inj).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  refine ⟨p.φ b,mem_nonZeroDivisors_iff_ne_zero.mpr nz,?_⟩
  intro n
  obtain ⟨c,hc⟩ := w n
  refine ⟨p.φ c,?_⟩
  have e := congrArg p.enter hc
  rw [Algebra.smul_def,map_mul,map_pow,enter_base,enter_base] at e
  rw [Algebra.smul_def]
  exact e

variable {F : Fin r → FractionRing A} (hF : ∀ i, IsAlmostIntegral A (F i))

omit [IsDomain A] [Algebra ℝ A] in
include hF in
theorem all_almost (x : generated F) : IsAlmostIntegral A (x : FractionRing A) := by
  have h : generated F ≤ completeIntegralClosure A (FractionRing A) := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact hF i
  exact h x.property

def representative (x : generated F) : Ambient ι :=
  (p.poly_image (all_almost hF x)).choose

theorem representative_spec (x : generated F) :
    inc ι (p.representative hF x) = p.enter (x : FractionRing A) :=
  (p.poly_image (all_almost hF x)).choose_spec

def realize : generated F →ₐ[ℝ] Ambient ι where
  toFun := p.representative hF
  map_zero' := by
    apply IsFractionRing.injective (Ambient ι) (FractionRing (Ambient ι))
    change inc ι _ = inc ι _
    rw [representative_spec,map_zero]
    exact map_zero _
  map_one' := by
    apply IsFractionRing.injective (Ambient ι) (FractionRing (Ambient ι))
    change inc ι _ = inc ι _
    rw [representative_spec,map_one]
    exact map_one _
  map_add' x y := by
    apply IsFractionRing.injective (Ambient ι) (FractionRing (Ambient ι))
    change inc ι _ = inc ι _
    rw [representative_spec,map_add,representative_spec,representative_spec]
    exact map_add _ _ _
  map_mul' x y := by
    apply IsFractionRing.injective (Ambient ι) (FractionRing (Ambient ι))
    change inc ι _ = inc ι _
    rw [representative_spec,map_mul,representative_spec,representative_spec]
    exact map_mul _ _ _
  commutes' c := by
    apply IsFractionRing.injective (Ambient ι) (FractionRing (Ambient ι))
    change inc ι _ = inc ι _
    rw [representative_spec]
    change p.enter (algebraMap A (FractionRing A) (algebraMap ℝ A c)) = _
    rw [enter_base,p.φ.commutes]

theorem realize_spec (x : generated F) :
    inc ι (p.realize hF x) = p.enter (x : FractionRing A) := p.representative_spec hF x

theorem realize_injective : Function.Injective (p.realize hF) := by
  intro x y h
  apply Subtype.ext
  exact p.enter.injective ((p.realize_spec hF x).symm.trans
    ((congrArg (inc ι) h).trans (p.realize_spec hF y)))

theorem realize_base (b : A) :
    p.realize hF (algebraMap A (generated F) b) = p.φ b := by
  apply IsFractionRing.injective (Ambient ι) (FractionRing (Ambient ι))
  exact (p.realize_spec hF _).trans (p.enter_base b)

theorem in_image (b : A) : p.φ b ∈ (p.realize hF).range :=
  ⟨_,p.realize_base hF b⟩

end Frame
end Persist.Horizon.Audit.Cone
