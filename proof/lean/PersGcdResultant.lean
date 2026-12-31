import PersBase
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Persistence §5.1. Work over ℤ[q] throughout. Relative primality in
ℤ[q][t] implies injectivity of the Sylvester map, hence the exceptional
specializations lie in the finite zero set of its nonzero determinant. -/
noncomputable section
namespace Persist.Gcd
open Polynomial Reeve
open scoped Classical

/-- A square coordinate matrix of an injective map over a domain has
nonzero determinant. Its source and target may be different modules. -/
private lemma det_ne_of_ker {R ι U W : Type*} [CommRing R] [IsDomain R]
    [Fintype ι] [DecidableEq ι] [AddCommMonoid U] [Module R U]
    [AddCommMonoid W] [Module R W] (b : Module.Basis ι R U) (c : Module.Basis ι R W)
    (f : U →ₗ[R] W) (h : ∀ x, f x = 0 → x = 0) :
    (LinearMap.toMatrix b c f).det ≠ 0 := by
  intro he
  obtain ⟨v, hv, hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  obtain ⟨x, rfl⟩ := b.equivFun.surjective v
  change ((LinearMap.toMatrix b c) f).mulVec (b.repr x) = 0 at hv'
  rw [LinearMap.toMatrix_mulVec_repr] at hv'
  have hf : f x = 0 := by
    apply c.equivFun.injective
    rw [map_zero]
    exact hv'
  exact hv (by rw [h x hf, map_zero])

/-- In a syzygy f q + g p = 0, relative primality forces f to divide p.
The prescribed degree bound then forces p and q to vanish. -/
lemma resultant_ne_of_relPrime (f g : BiPoly) (hf : f ≠ 0) (h : IsRelPrime f g) :
    resultant f g ≠ 0 := by
  rw [resultant, ← toMatrix_sylvesterMap' f g le_rfl le_rfl]
  apply det_ne_of_ker
  rintro ⟨⟨p, hp⟩, ⟨q, _⟩⟩ he
  have he' : f * q + g * p = 0 := congrArg Subtype.val he
  have hd : f ∣ g * p := by
    rw [eq_neg_of_add_eq_zero_right he']
    exact dvd_neg.mpr (dvd_mul_right _ _)
  have hfp := h.dvd_of_dvd_mul_left hd
  have hp0 : p = 0 := by
    by_contra hn
    have hl := degree_le_of_dvd hfp hn
    rw [degree_eq_natDegree hf] at hl
    exact (not_lt_of_ge hl) (mem_degreeLT.mp hp)
  have hq0 : q = 0 := by
    rw [hp0, mul_zero, add_zero] at he'
    exact (mul_eq_zero.mp he').resolve_left hf
  exact Prod.ext (Subtype.ext hp0) (Subtype.ext hq0)

/-- Away from finitely many q, no t can annihilate both cofactors.
The case H=1 also covers A=0 and constant cofactors. -/
lemma exceptions (H M : BiPoly) (h0 : H.coeff 0 = 1) (h : IsRelPrime H M) :
    ∃ S : Finset ℂ, ∀ t q : ℂ, q ∉ S → ev t q H = 0 → ev t q M ≠ 0 := by
  by_cases hd : H.natDegree = 0
  · have h1 : H = 1 := by rw [eq_C_of_natDegree_eq_zero hd, h0, map_one]
    exact ⟨∅, by simp [h1]⟩
  have hH : H ≠ 0 := by
    intro he
    exact hd (by rw [he, natDegree_zero])
  let r := resultant H M
  have hr : r ≠ 0 := resultant_ne_of_relPrime H M hH h
  have hr' : r.map (Int.castRingHom ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (f := Int.castRingHom ℂ) (Int.cast_injective (α := ℂ))).mpr hr
  obtain ⟨u, v, _, _, huv⟩ :=
    exists_mul_add_mul_eq_C_resultant H M le_rfl le_rfl (.inl hd)
  refine ⟨(finite_setOf_isRoot hr').toFinset, ?_⟩
  intro t q hq hHt hMt
  apply hq
  rw [Set.Finite.mem_toFinset]
  change (r.map (Int.castRingHom ℂ)).eval q = 0
  rw [eval_map]
  change qe q r = 0
  have he := DFunLike.congr_arg (ev t q) huv
  rw [map_add, map_mul, map_mul, hHt, hMt, zero_mul, zero_mul, zero_add, ev_C] at he
  exact he.symm

end Persist.Gcd
