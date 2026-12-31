import RlBasis

/-! For arbitrary nonempty lattice polytopes, the first two grades
are already saturated in height one. The first row of the join
also needs exactly the two scalar corrections from the join law. -/
noncomputable section
namespace Persist.Harmonic.Collision
open GeoJoin Reeve Finset
open scoped Classical
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 250000

namespace ClosedGrid
open Growth Growth.Grid MvPolynomial
variable {P : Body}

/-- Closed interpolation needs no reserve of one copy of each vertex. -/
lemma site (v : P.V) (n : ℕ) (k : P.V → ℕ) (h : (∑ i,k i) ≤ n) :
    ∃ x : Subtype (sites false P n), realPt (P:=P) x.val =
        delta (P:=P) v (fun i => (k i:ℝ)) + (n:ℝ) • node P v := by
  let a := n - ∑ i,k i
  let w (i : P.V) := k i + if i=v then a else 0
  have sumw : (∑ i,w i) = n := by
    simp only [w,sum_add_distrib,Fintype.sum_ite_eq']
    exact Nat.add_sub_of_le h
  let x : Pt P := fun j => ∑ i,(w i:ℤ) * P.mat i j
  have ha : inside P n x := by
    refine ⟨fun i => (w i:ℝ),fun i => Nat.cast_nonneg _,by simp only [← Nat.cast_sum,sumw],?_⟩
    intro j
    simp [x,node]
  refine ⟨⟨x,ha⟩,?_⟩
  have cast : (a:ℝ) = n - (∑ i,(k i:ℝ)) := by
    simp only [a,Nat.cast_sub h,Nat.cast_sum]
  funext j
  change (x j:ℝ) = (∑ i,(k i:ℝ) • (node P i-node P v)) j + ((n:ℝ) • node P v) j
  have hx (i : P.V) : (w i:ℝ) = (k i:ℝ)+if i=v then (a:ℝ) else 0 := by simp [w]
  rw [show (x j:ℝ)=∑ i, (w i:ℝ)*node P i j by simp [x,node]]
  simp only [sum_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,hx,
    mul_sub,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_sub_distrib,
    Fintype.sum_ite_eq',←sum_mul]
  rw [cast]
  ring

lemma inj (χ : Chart P) (v : P.V) (n j : ℕ) (h : j ≤ n) :
    Function.Injective (toFlag χ v false n j) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  have hdeg := (mem_restrictTotalDegree _ _ _).mp f.property
  let b := χ.take ((n:ℝ) • node P v - origin (P:=P) v n)
  obtain ⟨g,hg,he⟩ := pull (χ.take.comp (delta (P:=P) v)) b f.val
  have hz : g=0 := by
    by_contra hne
    obtain ⟨k,hk,hn⟩ := witness hne
    obtain ⟨x,hx⟩ := site (P:=P) v n k (by omega)
    apply hn
    have hh := congrFun (congrArg Subtype.val hf) x
    change eval (chartPts (n:=n) (s:=false) χ v x) f.val = 0 at hh
    rw [chartPts,hx,add_sub_assoc,map_add] at hh
    rw [he]
    exact hh
  apply Subtype.ext
  refine MvPolynomial.funext fun y => ?_
  obtain ⟨a,ha⟩ := delta_onto (P:=P) v _ (χ.here (y-b))
  have ht := he a
  rw [LinearMap.comp_apply,ha,χ.right,sub_add_cancel,hz,map_zero] at ht
  exact ht.symm

theorem rank (P : Body) [Nonempty P.V] (n j : ℕ) (h : j ≤ n) :
    Module.finrank ℝ (evalOn P (inside P n) j) = (dim P+j).choose (dim P) := by
  obtain ⟨χ⟩ := chart P
  obtain ⟨v⟩ := (inferInstance : Nonempty P.V)
  exact (LinearEquiv.ofBijective (toFlag χ v false n j)
    ⟨inj χ v n j h,toFlag_surj χ v false n j⟩).finrank_eq.symm.trans (rank_poly (dim P) j)

lemma bottom (P : Body) [Nonempty P.V] (n j : ℕ) (hn : 1 ≤ n) (hj : j < 2) :
    part P n j = part P 1 j := by
  haveI := part_finite P n j
  symm
  apply Submodule.eq_of_le_of_finrank_le (Flag.mono P j hn)
  rw [part_rank,part_rank,rankJump,rankJump,rank P n j (by omega),rank P 1 j (by omega),
      rank P n (j-1) (by omega),rank P 1 (j-1) (by omega)]

end ClosedGrid

theorem low_zero (P : Body) [Nonempty P.V] (n j : ℕ) (hn : 2≤n) (hj : j<2) :
    genCount P n j = 0 := by
  have he : part P n j = old P n j := by
    apply le_antisymm _ (old_le ..)
    intro F hF
    rw [ClosedGrid.bottom P n j (by omega) hj] at hF
    exact Submodule.subset_span
      ⟨1,n-1,j,0,one_pos,by omega,by omega,by omega,F,hF,1,one_mem P _,(mul_one _).symm⟩
  have h := genCount_add P n j
  rw [he] at h
  omega

namespace First
open Polynomial

lemma first_factor (F : GradedSeries) (q : ℕ) :
    PowerSeries.coeff 1 (binomialFactor 1 q * F) =
      PowerSeries.coeff 1 F - X^q * PowerSeries.coeff 0 F := by
  rw [binomialFactor,pow_one,sub_mul,one_mul,mul_assoc,map_sub,
    PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul]

lemma first_product (A B : GradedSeries) (ha : PowerSeries.coeff 0 A = 1)
    (hb : PowerSeries.coeff 0 B = 1) :
    PowerSeries.coeff 1 (A*B) = PowerSeries.coeff 1 A + PowerSeries.coeff 1 B := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [sum_range_succ,ha,hb,add_comm]

theorem joined (P Q : Body) [Nonempty P.V] [Nonempty Q.V] :
    PowerSeries.coeff 1 (grades (fuse P Q)) - X =
      PowerSeries.coeff 1 (grades P) + PowerSeries.coeff 1 (grades Q) - 1 := by
  have hp := (actual_grades P).at_zero
  have hq := (actual_grades Q).at_zero
  have hj := (actual_grades (fuse P Q)).at_zero
  have hz : PowerSeries.coeff 0 (grades P*grades Q) = 1 := by
    rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [hp,hq]
  have h := congrArg (PowerSeries.coeff 1)
    (join_law (actual_grades P) (actual_grades Q) (actual_grades (fuse P Q)))
  rw [mul_assoc,first_factor,first_factor,first_product _ _ hp hq,hj,hz,pow_one,pow_zero,
    mul_one,one_mul] at h
  exact h

end First

end Persist.Harmonic.Collision
