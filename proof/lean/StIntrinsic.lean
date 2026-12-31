import PersDimBasis
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Intrinsic polynomial growth of lattice slices

A maximal independent family of ambient coordinate projections on the direction
space separates points in each dilate, including the zeroth dilate. Counting
their integral values gives an upper bound with the intrinsic exponent.
-/
noncomputable section
namespace Persist
open GeoJoin Finset
open scoped Classical
set_option maxHeartbeats 1500000

namespace Intrinsic
variable {P : Body} {n : ℕ}

abbrev directions (P : Body) := vectorSpan ℝ (Set.range (node P))

theorem diff_mem [Nonempty P.V] (x y : Scene P n) :
    (fun j => (x.val j : ℝ) - (y.val j : ℝ)) ∈ directions P := by
  obtain ⟨v⟩ := (inferInstance : Nonempty P.V)
  obtain ⟨a,_,ha,hx⟩ := x.property
  obtain ⟨b,_,hb,hy⟩ := y.property
  have he : (fun j => (x.val j : ℝ) - (y.val j : ℝ)) =
      ∑ i, (a i - b i) • (node P i - node P v) := by
    funext j
    simp only [hx,hy,sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,mul_sub,
      sum_sub_distrib,←sum_mul,ha,hb,sub_mul]
    ring
  rw [he]
  refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_)
  exact vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self v)

def coord (P : Body) (j : P.A) : Module.Dual ℝ (directions P) :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : P.A => ℝ) j).domRestrict (directions P)

theorem separate {I : Type} (a : I → P.A)
    (hs : Submodule.span ℝ (Set.range (coord P ∘ a)) =
      Submodule.span ℝ (Set.range (coord P)))
    (z : directions P) (hz : ∀ i, coord P (a i) z = 0) (j : P.A) :
    coord P j z = 0 := by
  have h : Submodule.span ℝ (Set.range (coord P)) ≤
      LinearMap.ker (Module.Dual.eval ℝ (directions P) z) := by
    rw [←hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hz i
  exact h (Submodule.subset_span (Set.mem_range_self j))

theorem box_power (P : Body) [Nonempty P.V] (n : ℕ) :
    Nat.card (Scene P n) ≤ (2 * (n * radius P) + 1) ^ dim P := by
  obtain ⟨I,a,_,hs,hi⟩ := exists_linearIndependent' ℝ (coord P)
  letI : Finite I := hi.finite
  letI := Fintype.ofFinite I
  have hc : Fintype.card I ≤ dim P := by
    have h := hi.fintype_card_le_finrank
    rw [Subspace.dual_finrank_eq] at h
    exact h
  have hinj : Function.Injective (fun x : Scene P n => fun i : I => toBox P n x (a i)) := by
    intro x y he
    let z : directions P := ⟨_,diff_mem x y⟩
    have hz (i : I) : coord P (a i) z = 0 := by
      have he' : x.val (a i) = y.val (a i) := congrArg Subtype.val (congrFun he i)
      change (x.val (a i) : ℝ) - (y.val (a i) : ℝ) = 0
      rw [he',sub_self]
    apply Subtype.ext
    funext j
    have hj : (x.val j : ℝ) - (y.val j : ℝ) = 0 := separate a hs z hz j
    exact Int.cast_injective (α := ℝ) (sub_eq_zero.mp hj)
  apply (Nat.card_le_card_of_injective _ hinj).trans
  rw [Nat.card_fun,Nat.card_eq_fintype_card,Fintype.card_Icc,Int.card_Icc,Nat.card_eq_fintype_card]
  apply le_trans _ (Nat.pow_le_pow_right (by omega) hc)
  apply Nat.pow_le_pow_left
  omega

end Intrinsic

theorem intrinsic_box (P : Body) [Nonempty P.V] :
    ∃ C : ℕ, ∀ n : ℕ, Nat.card (Scene P n) ≤ C * (n+1)^dim P := by
  refine ⟨(2*radius P+1)^dim P, fun n => (Intrinsic.box_power P n).trans ?_⟩
  rw [←mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) _

end Persist
