import RhRank
import RhSample
import RuPieces

/-! A fresh generator in each required bidegree of the actual
harmonic algebra. Both the product span and the entire algebra
generated in smaller heights miss the same harmonic form. -/
noncomputable section
namespace Persist.Harmonic
open GeoJoin MvPolynomial Layers
open scoped Classical
set_option maxHeartbeats 2200000

theorem products_in_earlier {P : Body} {N J : ℕ} {F : Form P}
    (h : F ∈ Submodule.span ℝ (productsAt P N J)) :
    Polynomial.monomial N F ∈ Algebra.adjoin ℝ (earlierPieces P N) := by
  let T := Algebra.adjoin ℝ (earlierPieces P N)
  refine Submodule.span_induction
    (p:=fun G _ => Polynomial.monomial N G ∈ T) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨n,k,j,l,hn,hk,hN,_,G,hG,H,hH,rfl⟩
    have hg : Polynomial.monomial n G ∈ T :=
      Algebra.subset_adjoin ⟨n,j,by omega,G,hG,rfl⟩
    have hh : Polynomial.monomial k H ∈ T :=
      Algebra.subset_adjoin ⟨k,l,by omega,H,hH,rfl⟩
    have he := T.mul_mem hg hh
    rwa [Polynomial.monomial_mul_monomial,hN] at he
  · change Polynomial.monomial N (0 : Form P) ∈ T
    rw [map_zero]
    exact T.zero_mem
  · intro G H _ _ hg hh
    rw [map_add]
    exact T.add_mem hg hh
  intro c G _ hg
  rw [←Polynomial.smul_monomial]
  exact T.smul_mem hg c

namespace Fresh


end Fresh

end Persist.Harmonic
