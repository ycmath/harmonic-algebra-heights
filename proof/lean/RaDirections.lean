import RaGrid
import RjRows

/- The set of labels may contain repetitions. The room available for
   interpolation depends only on the dimension of the direction space. -/
noncomputable section
namespace Persist.Growth.Grid
open GeoJoin Finset
open scoped Classical
set_option maxHeartbeats 1600000

abbrev ambient (P : Body) := P.A → ℝ
abbrev space (P : Body) := Fin (dim P) → ℝ

structure Chart (P : Body) where
  take : ambient P →ₗ[ℝ] space P
  put : space P →ₗ[ℝ] ambient P
  here : ∀ y, put y ∈ Intrinsic.directions P
  left : ∀ y, y ∈ Intrinsic.directions P → put (take y) = y
  right : ∀ y, take (put y) = y

theorem chart (P : Body) : Nonempty (Chart P) := by
  let S := Intrinsic.directions P
  let e : S ≃ₗ[ℝ] space P :=
    LinearEquiv.ofFinrankEq S (space P) (by
      unfold space
      rw [Module.finrank_pi,Fintype.card_fin]
      rfl)
  obtain ⟨u,hu⟩ := S.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  have hv (z : S) : u (S.subtype z) = z := DFunLike.congr_fun hu z
  refine ⟨e.toLinearMap.comp u, S.subtype.comp e.symm.toLinearMap,
    fun y => (e.symm y).property, ?_, ?_⟩
  · intro y hy
    change S.subtype (e.symm (e (u (S.subtype ⟨y,hy⟩)))) = y
    rw [hv,LinearEquiv.symm_apply_apply]
    rfl
  · intro y
    change e (u (S.subtype (e.symm y))) = y
    rw [hv,LinearEquiv.apply_symm_apply]

variable {P : Body}

def delta (v : P.V) : (P.V → ℝ) →ₗ[ℝ] ambient P where
  toFun x := ∑ i,x i • (node P i - node P v)
  map_add' a b := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' c a := by simp only [Pi.smul_apply,mul_smul,smul_sum,RingHom.id_apply,smul_eq_mul]

theorem delta_onto (v : P.V) (y : ambient P) (hy : y ∈ Intrinsic.directions P) :
    ∃ w, delta (P:=P) v w = y := by
  have h : Intrinsic.directions P ≤ LinearMap.range (delta (P:=P) v) := by
    unfold Intrinsic.directions
    rw [vectorSpan_range_eq_span_range_vsub_right ℝ _ v]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    refine ⟨Pi.single i 1,?_⟩
    change ∑ j, (Pi.single i (1:ℝ) : P.V → ℝ) j • (node P j-node P v) = _
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
  exact h hy

def origin (v : P.V) (n : ℕ) : ambient P :=
  (∑ i,node P i) + ((n:ℝ)-Fintype.card P.V) • node P v

def realPt (x : Pt P) : ambient P := fun j => (x j : ℝ)

theorem within (s : Bool) (v : P.V) (n : ℕ) {x : Pt P} (hx : sites s P n x) :
    realPt (P:=P) x - origin (P:=P) v n ∈ Intrinsic.directions P := by
  obtain ⟨c,_,hc,he⟩ := sites_inside hx
  have ht : realPt (P:=P) x - origin (P:=P) v n =
      ∑ i, (c i-1) • (node P i - node P v) := by
    funext j
    simp only [origin, realPt, Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,sum_apply,he,mul_sub, sum_sub_distrib, ← sum_mul,
      sub_mul, one_mul, sum_const,card_univ,nsmul_eq_mul,hc]
    ring
  rw [ht]
  refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_)
  exact vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self v)

theorem grid_site (s : Bool) (v : P.V) (n : ℕ) (k : P.V → ℕ)
    (h : (∑ i,k i) + Fintype.card P.V ≤ n) :
    ∃ x : Subtype (sites s P n), realPt (P:=P) x.val =
        delta (P:=P) v (fun i => (k i:ℝ)) + origin (P:=P) v n := by
  let a := n - ((∑ i,k i) + Fintype.card P.V)
  let w (i : P.V) := k i + 1 + if i = v then a else 0
  have sumw : (∑ i,w i) = n := by
    simp only [w,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,
      Fintype.sum_ite_eq']
    dsimp [a]
    omega
  let x : Pt P := fun j => ∑ i,(w i:ℤ) * P.mat i j
  have ha : Extension.Center P n x := by
    refine ⟨fun i => (w i:ℝ),fun i => ?_,by simp only [← Nat.cast_sum,sumw],?_⟩
    · exact Nat.cast_pos.mpr (by unfold w;omega)
    · intro j
      simp [x,node]
  have hs : sites s P n x := by
    cases s
    · exact ha.inside
    · exact ha
  refine ⟨⟨x,hs⟩,?_⟩
  have cast : (a:ℝ) = n - (∑ i,(k i:ℝ)) - Fintype.card P.V := by
    simp only [a,Nat.cast_sub h,Nat.cast_add,Nat.cast_sum]
    ring
  funext j
  change (x j:ℝ) = (∑ i,(k i:ℝ) • (node P i - node P v)) j + origin (P:=P) v n j
  have hx (i : P.V) : (w i:ℝ) = (k i:ℝ)+1+if i=v then (a:ℝ) else 0 := by simp [w]
  rw [show (x j:ℝ)=∑ i, (w i:ℝ)*node P i j by simp [x,node]]
  simp only [origin,sum_apply,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,hx,
    mul_sub,add_mul,one_mul,ite_mul,zero_mul,sum_add_distrib,sum_sub_distrib,
    Fintype.sum_ite_eq',←sum_mul]
  rw [cast]
  ring
end Persist.Growth.Grid
