import VbPrimitive

noncomputable section
namespace Persist.Cap
open GeoJoin Harmonic Growth Finset
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 225000

open Half Growth.Parity Reeve
variable {P Q : Body} {d y : ℕ}

lemma point_mark : Mark GeoJoin.pure 0 0 := by
  haveI := valid_ne valid_pure
  have he : (bn 1 0 : GradedSeries)*series false GeoJoin.pure = ((1:BiPoly):GradedSeries) := by
    obtain ⟨E,hE,hc⟩ := pure_formula
    rw [mul_one,hE.unique (actual_grades _)] at hc
    rw [closed,hc]
  have hi : Clearing (series true GeoJoin.pure) Polynomial.X (bn 1 0) := by
    refine ⟨bn_nonzero _ _ (by decide),?_⟩
    rw [ReciprocalJoin.point_shift,mul_left_comm,he,Polynomial.coe_one,mul_one,Polynomial.coe_X]
  have hclosed : Clearing (series false GeoJoin.pure) 1 (bn 1 0) :=
    ⟨bn_nonzero _ _ (by decide),he⟩
  let a : RationalAt false GeoJoin.pure := hclosed.rat
  let b : RationalAt true GeoJoin.pure := hi.rat
  have h0 : amount false GeoJoin.pure a = 0 := by
    rw [amount_of a (model _ _) hclosed,dim_valid valid_pure,qdeg_bn]
    simp [qdeg,GeoJoin.pure]
  have h1 : amount true GeoJoin.pure b = 0 := by
    rw [amount_of b (model _ _) hi,dim_valid valid_pure,qdeg_bn]
    simp [qdeg,GeoJoin.pure]
  refine ⟨⟨valid_ne valid_pure,valid_pure.ind,valid_pure.count⟩,valid_pure.split,inside_pure ..,
    by rw [dim_valid valid_pure];simp [GeoJoin.pure],a,b,h0,h1,?_⟩
  rw [inf_value b hi,ht_bn,ht,flip_X,Polynomial.leadingCoeff_C,Polynomial.natDegree_X,sub_self]

#print axioms point_mark
end Persist.Cap
