import VsSeries

/-! Positive-degree generators split as an actual direct sum of
quotients. The height-one constant is common to both inputs. -/
noncomputable section
namespace Persist.Vertex
open GeoJoin Harmonic Harmonic.Face Finset MvPolynomial
open CentralJoin (Quant)
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

variable {P Q : Body} {n j : ℕ}

def joinGen (v : P.V) (q : Quant Q) (n j : ℕ) :
    Gen P n j × Gen Q n j →ₗ[ℝ] Gen (S P Q v) n j :=
  (induced n j (liftP P Q v) (fun h => liftP_mem v q h)).coprod
    (induced n j (liftQ P Q v) (fun h => liftQ_mem v q h))

def dropGen (v : P.V) (q : Quant Q) (n j : ℕ) :
    Gen (S P Q v) n j →ₗ[ℝ] Gen P n j × Gen Q n j :=
  (induced n j (dropP P Q v) (fun h => dropP_mem v q h)).prod
    (induced n j (dropQ P Q v) (fun h => dropQ_mem v q h))

lemma join_mk (v : P.V) (q : Quant Q) (f : part P n j) (g : part Q n j) :
    joinGen v q n j ((relations P n j).mkQ f,(relations Q n j).mkQ g) =
      (relations (S P Q v) n j).mkQ ⟨liftP P Q v f.val + liftQ P Q v g.val,
        Submodule.add_mem _ (liftP_mem v q f.property) (liftQ_mem v q g.property)⟩ := rfl

lemma drop_mk (v : P.V) (q : Quant Q) (f : part (S P Q v) n j) :
    dropGen v q n j ((relations (S P Q v) n j).mkQ f) =
      ((relations P n j).mkQ ⟨dropP P Q v f.val,dropP_mem v q f.property⟩,
       (relations Q n j).mkQ ⟨dropQ P Q v f.val,dropQ_mem v q f.property⟩) := rfl

theorem left_inverse (v : P.V) (q : Quant Q) (hj : 0 < j) :
    Function.LeftInverse (dropGen v q n j) (joinGen v q n j) := by
  rintro ⟨a,b⟩
  obtain ⟨f,rfl⟩ := (relations P n j).mkQ_surjective a
  obtain ⟨g,rfl⟩ := (relations Q n j).mkQ_surjective b
  rw [join_mk,drop_mk]
  apply Prod.ext
  · apply congrArg (relations P n j).mkQ
    apply Subtype.ext
    change dropP P Q v (liftP P Q v f.val + liftQ P Q v g.val) = f.val
    rw [map_add,dropP_self,dropP_other,IsHomogeneous.coeff_eq_zero g.property.1
      (by simpa using hj.ne),map_zero,add_zero]
  apply congrArg (relations Q n j).mkQ
  apply Subtype.ext
  change dropQ P Q v (liftP P Q v f.val + liftQ P Q v g.val) = g.val
  rw [map_add,dropQ_self,dropQ_other,IsHomogeneous.coeff_eq_zero f.property.1
    (by simpa using hj.ne),map_zero,zero_add]

theorem spans (v : P.V) (q : Quant Q) (n j : ℕ) :
    part (S P Q v) n j ≤ old (S P Q v) n j ⊔
      ((part P n j).map (liftP P Q v).toLinearMap ⊔ (part Q n j).map (liftQ P Q v).toLinearMap) := by
  rw [packet_span v q]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,b,i,k,rfl,rfl,F,hf,G,hg,rfl⟩
  by_cases ha : a=0
  · subst a
    by_cases hi : i=0
    · subst i
      have e := totalDegree_eq_zero_iff_eq_C.mp
        (Nat.eq_zero_of_le_zero (IsHomogeneous.totalDegree_le hf.1))
      rw [zero_add,zero_add,e,algHom_C,←Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.mem_sup_right
        (Submodule.mem_sup_right (Submodule.mem_map_of_mem hg)))
    rw [height_zero (Nat.pos_of_ne_zero hi) hf,map_zero,zero_mul]
    exact Submodule.zero_mem _
  by_cases hb : b=0
  · subst b
    by_cases hk : k=0
    · subst k
      have e := totalDegree_eq_zero_iff_eq_C.mp
        (Nat.eq_zero_of_le_zero (IsHomogeneous.totalDegree_le hg.1))
      rw [add_zero,add_zero,e,algHom_C,mul_comm,←Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.mem_sup_right
        (Submodule.mem_sup_left (Submodule.mem_map_of_mem hf)))
    rw [height_zero (Nat.pos_of_ne_zero hk) hg,map_zero,mul_zero]
    exact Submodule.zero_mem _
  apply Submodule.mem_sup_left
  exact Submodule.subset_span ⟨a,b,i,k,by omega,by omega,rfl,rfl,_,
    liftP_mem v q hf,_,liftQ_mem v q hg,rfl⟩

theorem onto (v : P.V) (q : Quant Q) (n j : ℕ) :
    Function.Surjective (joinGen v q n j) := by
  intro a
  obtain ⟨f,rfl⟩ := (relations (S P Q v) n j).mkQ_surjective a
  obtain ⟨z,hz,y,hy,he⟩ := Submodule.mem_sup.mp (spans v q n j f.property)
  obtain ⟨_,⟨u,hu,rfl⟩,_,⟨w,hw,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hy
  refine ⟨((relations P n j).mkQ ⟨u,hu⟩,(relations Q n j).mkQ ⟨w,hw⟩),?_⟩
  rw [join_mk]
  apply Eq.symm
  apply (Submodule.Quotient.eq _).mpr
  change f.val - (liftP P Q v u + liftQ P Q v w) ∈ old (S P Q v) n j
  change z + (liftP P Q v u + liftQ P Q v w) = f.val at he
  rw [←he,add_sub_cancel_right]
  exact hz

def splitGen (v : P.V) (q : Quant Q) (n j : ℕ) (hj : 0 < j) :
    (Gen P n j × Gen Q n j) ≃ₗ[ℝ] Gen (S P Q v) n j :=
  LinearEquiv.ofBijective _ ⟨(left_inverse v q hj).injective,onto v q n j⟩

theorem positive (v : P.V) (q : Quant Q) (n j : ℕ) (hj : 0 < j) :
    genCount (S P Q v) n j = genCount P n j + genCount Q n j := by
  haveI := part_finite P n j
  haveI := part_finite Q n j
  exact (splitGen v q n j hj).finrank_eq.symm.trans (Module.finrank_prod ..)

end Persist.Vertex
