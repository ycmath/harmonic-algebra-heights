import PersJoinAssemble
import PersRanks

/-!
A direct formal-series comparison. A label (a,b,r) in the join has
weight q^(ord a + ord b + r). The ordinary product counts the same
labels with weight q^(ord a + ord b), via the slice equivalence.
The two contributions agree at r = 0. Shifting r by one accounts for
the factors (1-tq) and (1-t), respectively.
-/
noncomputable section
namespace Persist.Join
open GeoJoin Finset Polynomial
open Reeve (GradedSeries binomialFactor)
open scoped Classical
set_option maxHeartbeats 1700000

variable {P Q : Body} {A : Code P} {B : Code Q} {E F G : GradedSeries} {n : ℕ}

theorem coeff_of_basis (hp : Based P) (ha : Basis A) (hE : Models P E) (n : ℕ)
    [Fintype (Level A n)] :
    PowerSeries.coeff n E = ∑ i : Level A n, X^(A.ord i.val) := by
  apply Polynomial.ext
  intro L
  rw [hE,grade_eq,based_layer hp (scene_finite P) ha,Polynomial.finset_sum_coeff,card_filter]
  simp [Polynomial.coeff_X_pow,eq_comm]

abbrev PairLevel (A : Code P) (B : Code Q) (n : ℕ) := Level (merge A B) n

def pairOrd (A : Code P) (B : Code Q) (i : PairLevel A B n) :=
  A.ord i.val.1 + B.ord i.val.2.1

def height (A : Code P) (B : Code Q) (i : PairLevel A B n) := i.val.2.2

theorem coeff_product (hp : Based P) (hq : Based Q) (ha : Basis A) (hb : Basis B)
    (hE : Models P E) (hF : Models Q F) (n : ℕ) [Fintype (PairLevel A B n)] :
    PowerSeries.coeff n (E * F) = ∑ i : PairLevel A B n, X^(pairOrd A B i) := by
  haveI := ha.finite
  haveI := hb.finite
  letI fa (k : ℕ) := Fintype.ofFinite (Level A k)
  letI fb (k : ℕ) := Fintype.ofFinite (Level B k)
  let e : PairLevel A B n ≃ (Σ k : Fin (n+1), Level A k.val × Level B (n-k.val)) := sliceEq A B (liftProbe A B) n
  let W := fun j : Σ k : Fin (n+1), Level A k.val × Level B (n-k.val) =>
    (X^(A.ord j.2.1.val) * X^(B.ord j.2.2.val) : Polynomial ℤ)
  have hsum : (∑ i : PairLevel A B n, (X^(pairOrd A B i) : Polynomial ℤ)) = ∑ j, W j := by
    apply Fintype.sum_equiv e
    intro i
    exact pow_add X (A.ord i.val.1) (B.ord i.val.2.1)
  rw [hsum, Fintype.sum_sigma, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [coeff_of_basis hp ha hE,coeff_of_basis hq hb hF,
    Finset.sum_mul_sum,Fintype.sum_prod_type]

def shift (A : Code P) (B : Code Q) (i : PairLevel A B n) : PairLevel A B (n+1) :=
  ⟨(i.val.1,i.val.2.1,i.val.2.2+1),Nat.succ_le_succ i.property⟩

theorem shift_sum (A : Code P) (B : Code Q) (n : ℕ)
    [Fintype (PairLevel A B n)] [Fintype (PairLevel A B (n+1))] :
    (∑ i : PairLevel A B n,
      (X * X^((merge A B).ord i.val) - X^(pairOrd A B i) : Polynomial ℤ)) =
    ∑ i : PairLevel A B (n+1), (X^((merge A B).ord i.val) - X^(pairOrd A B i)) := by
  classical
  let S := univ.filter (fun i : PairLevel A B (n+1) => height A B i ≠ 0)
  refine Eq.trans ?_ (sum_subset (show S ⊆ univ from subset_univ _) ?_)
  · refine sum_bij (fun i _ => shift A B i) ?_ ?_ ?_ ?_
    · intro i _
      exact mem_filter.mpr ⟨mem_univ _,Nat.succ_ne_zero _⟩
    · rintro ⟨⟨a,b,r⟩,hi⟩ _ ⟨⟨c,d,s⟩,hj⟩ _ he
      have he' : (a,b,r+1) = (c,d,s+1) := congrArg Subtype.val he
      simp only [Prod.mk.injEq,Nat.succ_inj] at he'
      exact Subtype.ext (Prod.ext he'.1 (Prod.ext he'.2.1 he'.2.2))
    · rintro ⟨⟨a,b,r⟩,hi⟩ hm
      have hn : r ≠ 0 := (mem_filter.mp hm).2
      cases r with
      | zero => exact (hn rfl).elim
      | succ r =>
        have h : A.cost a + B.cost b + (r+1) ≤ n+1 := hi
        exact ⟨⟨(a,b,r),Nat.le_of_succ_le_succ h⟩,mem_univ _,rfl⟩
    · intro i _
      change X * X^((merge A B).ord i.val) - _ = X^((merge A B).ord i.val+1) - _
      rw [pow_succ']
      rfl
  · intro i _ hi
    have hz : height A B i = 0 :=
      by_contra fun hne => hi (mem_filter.mpr ⟨mem_univ _,hne⟩)
    change X^(pairOrd A B i + height A B i) - X^(pairOrd A B i) = (0 : Polynomial ℤ)
    rw [hz,add_zero,sub_self]

theorem coeff_shift (hp : Based P) (hq : Based Q) (ha : Basis A) (hb : Basis B)
    (hE : Models P E) (hF : Models Q F) (hG : Models (fuse P Q) G) (n : ℕ) :
    PowerSeries.coeff n G - PowerSeries.coeff n (E * F) =
      PowerSeries.coeff n (PowerSeries.X * G) * X - PowerSeries.coeff n (PowerSeries.X * (E * F)) := by
  have hg := merge_basis_of_based hp hq (scene_finite P) (scene_finite Q) ha hb
  haveI := hg.finite
  letI fg (m : ℕ) := Fintype.ofFinite (PairLevel A B m)
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_X_mul, zero_mul,sub_zero,
      coeff_of_basis (based_fuse P hq) hg hG, coeff_product hp hq ha hb hE hF,sub_eq_zero]
    apply sum_congr rfl
    intro i _
    have hi : A.cost i.val.1 + B.cost i.val.2.1 + height A B i ≤ 0 := i.property
    change X^(pairOrd A B i + height A B i) = X^(pairOrd A B i)
    rw [show height A B i = 0 by omega,add_zero]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_succ_X_mul,
      coeff_of_basis (based_fuse P hq) hg hG,coeff_product hp hq ha hb hE hF,
      coeff_of_basis (based_fuse P hq) hg hG,coeff_product hp hq ha hb hE hF,mul_comm _ X,
      mul_sum, ←sum_sub_distrib, ←sum_sub_distrib]
    exact (shift_sum A B n).symm

theorem based_law (hp : Based P) (hq : Based Q)
    (hE : Models P E) (hF : Models Q F) (hG : Models (fuse P Q) G) :
    binomialFactor 1 1 * G = binomialFactor 1 0 * E * F := by
  have ha := code_basis hp (scene_finite P) (eval_top P)
  have hb := code_basis hq (scene_finite Q) (eval_top Q)
  rw [mul_assoc (binomialFactor 1 0),binomialFactor,binomialFactor,pow_one,pow_zero,
    pow_one,map_one,one_mul,sub_mul,one_mul,sub_mul,one_mul,mul_assoc]
  apply PowerSeries.ext
  intro n
  rw [map_sub, map_sub,PowerSeries.coeff_C_mul, mul_comm X]
  linear_combination coeff_shift hp hq ha hb hE hF hG n

end Persist.Join
