import AttachFace

noncomputable section
namespace Persist.Horizon.Audit.Cone
open GeoJoin Harmonic MvPolynomial
open scoped Classical
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000

namespace Chart
variable {P : Body} {a : ℕ} (c : Chart P a)

def lifted (f : algebra P) : Mult P.A := (all_lift c f).choose

lemma equation (f : algebra P) : shear (tick c.e) (c.lifted f) =
    inflate (lengthD c.e) f.val := (all_lift c f).choose_spec.1

def into : (algebra P) →ₐ[ℝ] Mult P.A where
  toFun := c.lifted
  map_one' := by
    apply shear_inj (tick c.e)
    rw [equation,map_one]
    exact map_one _
  map_zero' := by
    apply shear_inj (tick c.e)
    rw [equation,map_zero]
    exact map_zero _
  map_mul' f g := by
    apply shear_inj (tick c.e)
    rw [equation,map_mul,equation,equation]
    exact map_mul _ _ _
  map_add' f g := by
    apply shear_inj (tick c.e)
    rw [equation,map_add,equation,equation]
    exact map_add _ _ _
  commutes' r := by
    apply shear_inj (tick c.e)
    rw [equation,AlgHom.commutes]
    exact AlgHom.commutes _ r

lemma into_inj : Function.Injective c.into := by
  intro f g he
  have x := congrArg (shear (tick c.e)) (show c.lifted f = c.lifted g from he)
  rw [equation,equation] at x
  exact Subtype.ext (inflate_inj (goodD c.pos) x)

lemma into_range (n j : ℕ) (F : Form P) (hf : F ∈ part P n j) (y : Mult P.A)
    (he : shear (tick c.e) y = rename some F * X none ^ (n*lengthD c.e)) :
    y ∈ c.into.range := by
  have hp : Polynomial.monomial n F ∈ algebra P :=
    Algebra.subset_adjoin ⟨n,j,F,hf,rfl⟩
  let u : algebra P := ⟨_,hp⟩
  refine ⟨u, shear_inj (tick c.e) ?_⟩
  rw [he]
  exact (c.equation u).trans (inflate_mono _ n F)

end Chart
end Persist.Horizon.Audit.Cone
