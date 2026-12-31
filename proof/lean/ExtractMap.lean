import ExtractEdge

noncomputable section
namespace Persist.Horizon.Audit.Cone
open GeoJoin Harmonic MvPolynomial
open scoped Classical
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000
namespace Boundary
variable {P : Body} {a d : ℕ} (c : Chart P a)

/-- The actual height variable, not a generic linear form. -/
def z (P : Body) [Nonempty P.V] : algebra P :=
  ⟨Polynomial.X,Algebra.subset_adjoin
    ⟨1,0,1,Harmonic.one_mem P 1,by rw [Polynomial.monomial_one_right_eq_X_pow,pow_one]⟩⟩

lemma zi [Nonempty P.V] : c.into (z P) = X none ^ lengthD c.e := by
  apply shear_inj (tick c.e)
  rw [map_pow,shear_z]
  refine (c.equation (z P)).trans ?_
  change inflate _ Polynomial.X = _
  rw [← pow_one (Polynomial.X : Big P),← Polynomial.monomial_one_right_eq_X_pow,
      inflate_mono,map_one,one_mul,one_mul]

def projMap : algebra P →ₐ[ℝ] MvPolynomial (Kept c.J) ℝ := (extract c.J).comp c.into

lemma z_vanish [Nonempty P.V] : projMap c (z P) = 0 := by
  rw [projMap,AlgHom.comp_apply,zi,map_pow,extract_zero,zero_pow (goodD c.pos).ne']

lemma z_clear [Nonempty P.V] (i : Option P.A) (m : ℕ) :
    c.into (z P) * ((X i : Mult P.A)^c.periodAt i)^m ∈ c.into.range := by
  by_cases hi : i ∈ bad c.J
  · cases i with
    | none => exact False.elim (zero_good _ hi)
    | some i =>
      rw [zi]; exact c.delayed i ((in_bad _ _).mp hi) m
  exact c.into.range.mul_mem ⟨_,rfl⟩ (c.into.range.pow_mem (c.frame.present i hi) m)

lemma hits (i : Kept c.J) :
    (X i : MvPolynomial (Kept c.J) ℝ)^(c.e i.val) ∈ (projMap c).range := by
  obtain ⟨x,hx⟩ := c.ray _ i.property
  change c.into x = _ at hx
  refine ⟨x,?_⟩
  change extract c.J (c.into x) = _
  rw [hx,map_pow,extract_i]

lemma kept_card : Fintype.card (Kept c.J) = Fintype.card P.A - a := by
  exact (Fintype.card_subtype_compl (fun i => i ∈ c.J)).trans
    (congrArg (Fintype.card P.A - ·) ((Fintype.card_coe c.J).trans c.count))

end Boundary
end Persist.Horizon.Audit.Cone
