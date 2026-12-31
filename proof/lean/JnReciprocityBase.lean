import JnInside

/-! Graded reciprocity as equality of rational functions at every
common regular point of the torus. No evaluation of a formal power
series beyond a radius of convergence is involved. -/
noncomputable section
namespace Persist
open GeoJoin Reeve
open scoped Classical
set_option maxHeartbeats 1600000

def Value (E : GradedSeries) (t q u : ℂ) : Prop :=
  ∃ D N : BiPoly, (D:GradedSeries)*E = (N:GradedSeries) ∧ ev t q D ≠ 0 ∧
    ev t q N = ev t q D * u

theorem Value.of_clear {E : GradedSeries} {D N : BiPoly} {t q : ℂ}
    (he : (D:GradedSeries)*E = (N:GradedSeries)) (hd : ev t q D≠0) :
    Value E t q (ev t q N / ev t q D) :=
  ⟨D,N,he,hd,(mul_div_cancel₀ _ hd).symm⟩

/-- For rational series the regular-point formulation is independent of
the presentation, even if a particular numerator and denominator have a
common zero. Used only for full-dimensional P with both clearings. -/
def Reciprocal (P : Body) : Prop :=
  ∃ I : GradedSeries, ModelsOpen P I ∧ ∀ t q u v : ℂ, t ≠ 0 → q ≠ 0 →
    Value I t q u → Value (grades P) t⁻¹ q⁻¹ v →
    q^(dim P)*u = (-1:ℂ)^(dim P+1)*v

end Persist
