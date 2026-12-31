import DaGrades

noncomputable section
namespace Persist.CentralJoin
open GeoJoin Harmonic Finset Growth
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 250000

open Face Half
variable {P Q : Body} {n j : ℕ}

abbrev Pick (P Q : Body) (n j : ℕ) := Seats P n j ⊕ Seats Q n j

def pairForm (P Q : Body) (n j : ℕ) : Pick P Q n j → Form (D P Q)
  | .inl s => left P Q (rep P n j s)
  | .inr s => right P Q (rep Q n j s)

def project (P Q : Body) (n j : ℕ) : Pick P Q n j → Form (D P Q) →ₗ[ℝ] ℝ
  | .inl s => (lens P n j s).comp (dropL P Q).toLinearMap
  | .inr s => (lens Q n j s).comp (dropR P Q).toLinearMap

def pool (P Q : Body) (n j : ℕ) :=
  old (D P Q) n j ⊔ Submodule.span ℝ (Set.range (pairForm P Q n j))

lemma pureL (Q : Body) {F : Form P} (hf : F ∈ part P n j) :
    left P Q F ∈ pool P Q n j := by
  refine generate_map (R:=D P Q) (left P Q).toLinearMap ?_ ?_ hf
  · exact fun _ h => Submodule.mem_sup_left (old_mem (P:=P) (Q:=D P Q) (left P Q)
     (fun h => left_part Q h) h)
  intro s
  exact Submodule.mem_sup_right (Submodule.subset_span ⟨.inl s,rfl⟩)

lemma pureR (P : Body) {F : Form Q} (hf : F ∈ part Q n j) :
    right P Q F ∈ pool P Q n j := by
  refine generate_map (R:=D P Q) (right P Q).toLinearMap ?_ ?_ hf
  · exact fun _ h => Submodule.mem_sup_left (old_mem (P:=Q) (Q:=D P Q) (right P Q)
      (fun h => right_part P h) h)
  intro s
  exact Submodule.mem_sup_right (Submodule.subset_span ⟨.inr s,rfl⟩)

theorem full (p : Quant P) (q : Quant Q) (hn : 0<n) (j : ℕ) :
    part (D P Q) (n+1) j = pool P Q (n+1) j := by
  apply le_antisymm _ (sup_le (old_le ..) (Submodule.span_le.mpr ?_))
  · rw [packet_span p q n j]
    apply Submodule.span_le.mpr
    rintro _ (⟨a,b,i,k,he,hl,F,hF,G,hG,rfl⟩|⟨k,rfl,F,hF,rfl⟩|⟨k,rfl,F,hF,rfl⟩)
    · by_cases ha : a=0
      · subst a
        rw [zero_add] at he
        subst b
        by_cases hi : i=0
        · subst i
          rw [zero_add] at hl
          subst k
          have h := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
            (Nat.eq_zero_of_le_zero (MvPolynomial.IsHomogeneous.totalDegree_le hF.1))
          rw [h,MvPolynomial.algHom_C,←Algebra.smul_def]
          exact Submodule.smul_mem _ _ (pureR P hG)
        rw [height_zero (by omega) hF,map_zero,zero_mul]
        exact Submodule.zero_mem _
      by_cases hb : b=0
      · subst b
        rw [add_zero] at he
        subst a
        by_cases hk : k=0
        · subst k
          rw [add_zero] at hl
          subst i
          have h := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
            (Nat.eq_zero_of_le_zero (MvPolynomial.IsHomogeneous.totalDegree_le hG.1))
          rw [h,MvPolynomial.algHom_C,mul_comm,←Algebra.smul_def]
          exact Submodule.smul_mem _ _ (pureL Q hF)
        rw [height_zero (by omega) hG,map_zero,mul_zero]
        exact Submodule.zero_mem _
      exact Submodule.mem_sup_left (Submodule.subset_span
        ⟨a,b,i,k,by omega,by omega,he,hl,_,left_part Q hF,_,right_part P hG,rfl⟩)
    · exact Submodule.mem_sup_left (Submodule.subset_span
        ⟨1,n,1,k,one_pos,hn,by omega,by omega,_,unit_part p q,F,hF,rfl⟩)
    exact Submodule.mem_sup_left (Submodule.subset_span
      ⟨1,n,2,k,one_pos,hn,by omega,by omega,_,square_part p q,F,hF,rfl⟩)
  rintro _ ⟨s|s,rfl⟩
  · exact left_part Q (rep_mem ..)
  exact right_part P (rep_mem ..)

lemma dual_kill (p : Quant P) (q : Quant Q) (i : Pick P Q n j)
    {F : Form (D P Q)} (h : F ∈ old (D P Q) n j) :
    project P Q n j i F = 0 := by
  rcases i with i|i
  · exact lens_old i (old_mem (P:=D P Q) (Q:=P) (dropL P Q) (fun h => dropL_part p q h) h)
  exact lens_old i (old_mem (P:=D P Q) (Q:=Q) (dropR P Q) (fun h => dropR_part p q h) h)

lemma read (hj : 0<j) (i k : Pick P Q n j) :
    project P Q n j i (pairForm P Q n j k) = if i=k then 1 else 0 := by
  rcases i with i|i <;> rcases k with k|k
  · change lens P n j i (dropL P Q (left P Q (rep P n j k))) = _
    rw [dropL_left,lens_rep];simp
  · change lens P n j i (dropL P Q (right P Q (rep Q n j k))) = _
    rw [dropL_right P hj (rep_mem ..),map_zero,if_neg (by simp)]
  · change lens Q n j i (dropR P Q (left P Q (rep P n j k))) = _
    rw [dropR_left Q hj (rep_mem ..),map_zero,if_neg (by simp)]
  change lens Q n j i (dropR P Q (right P Q (rep Q n j k))) = _
  rw [dropR_right,lens_rep];simp

theorem higher (p : Quant P) (q : Quant Q) (n j : ℕ) (hn : 2≤n) :
    genCount (D P Q) n j=genCount P n j + genCount Q n j := by
  by_cases hj : j=0
  · haveI := p.simple.ne
    haveI := q.simple.ne
    haveI := (quant p q).simple.ne
    rw [Collision.low_zero _ _ _ hn (by omega),Collision.low_zero _ _ _ hn (by omega),
      Collision.low_zero _ _ _ hn (by omega),zero_add]
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  rw [dual_count (pairForm P Q (a+1) j) (project P Q (a+1) j)
    (full p q (by omega) j) (fun i => dual_kill p q i) (read (by omega))]
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]

end Persist.CentralJoin
