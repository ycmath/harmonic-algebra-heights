import UeBox

/-! The k=0 face is exceptional. Only the positive k part has a
period starting at its first index. -/
noncomputable section
namespace Persist.Horizon.Corner
open GeoJoin Reeve Polynomial Finset Partners Growth
open scoped Classical
variable [sc : Scale]
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

def zeroK (t : Data) (s : Bool) (p : Edge t s) : Strip t s := (0,p)
def plusK (t : Data) (s : Bool) (x : Strip t s) : Strip t s := (x.1+1,x.2)
def trimK (t : Data) (s : Bool) (x : Block t s) : Strip t s := (x.1.val,x.2)
lemma zero_inj (t : Data) (s : Bool) : Function.Injective (zeroK t s) :=
  fun _ _ e => (Prod.mk.inj e).2
lemma plus_inj (t : Data) (s : Bool) : Function.Injective (plusK t s) :=
  fun _ _ e => Prod.ext (Nat.add_right_cancel (Prod.mk.inj e).1) (Prod.mk.inj e).2
lemma trim_inj (t : Data) (s : Bool) : Function.Injective (trimK t s) :=
  fun _ _ e => Prod.ext (Fin.ext (Prod.mk.inj e).1) (Prod.mk.inj e).2

def face (t : Data) (s : Bool) := (strip t s).restrict (zeroK t s) (zero_inj t s)
def pos (t : Data) (s : Bool) := (strip t s).restrict (plusK t s) (plus_inj t s)
def block (t : Data) (s : Bool) := (pos t s).restrict (trimK t s) (trim_inj t s)

lemma separate (t : Data) (s : Bool) : (strip t s).gen = (pos t s).gen + (face t s).gen := by
  ext1 n
  let U := ((pos t s).bag n).image (plusK t s)
  let V := ((face t s).bag n).image (zeroK t s)
  have hd : Disjoint U V := by
    rw [disjoint_left]
    intro i hU hV
    obtain ⟨x,_,rfl⟩ := mem_image.mp hU
    obtain ⟨y,_,h⟩ := mem_image.mp hV
    exact Nat.succ_ne_zero _ (Prod.mk.inj h).1.symm
  have he : (strip t s).bag n = U ∪ V := by
    ext i
    rw [Levels.mem_bag,mem_union]
    constructor
    · intro ht
      rcases i with ⟨(_|i),p⟩
      · exact Or.inr (mem_image.mpr ⟨p,(Levels.mem_bag (face t s) n p).mpr ht,rfl⟩)
      exact Or.inl (mem_image.mpr ⟨(i,p),(Levels.mem_bag (pos t s) n (i,p)).mpr ht,rfl⟩)
    rintro (hU|hV)
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hU
      exact (Levels.mem_bag (pos t s) n x).mp hx
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hV
    exact (Levels.mem_bag (face t s) n x).mp hx
  simp only [Levels.gen,PowerSeries.coeff_mk,map_add,Levels.row]
  rw [he,sum_union hd,sum_image (plus_inj _ _).injOn,sum_image (zero_inj _ _).injOn]
  rfl

lemma remove_k (t : Data) (s : Bool) :
    (bn 1 (horizontal t s) : GradedSeries) * (pos t s).gen = (block t s).gen := by
  let f (x : Strip t s) : Strip t s := (x.1+horizontal t s,x.2)
  refine Levels.strip _ f (trimK t s) ?_ (trim_inj t s) ?_ ?_ _ _ ?_ ?_
  · intro x y he
    exact Prod.ext (Nat.add_right_cancel (Prod.mk.inj he).1) (Prod.mk.inj he).2
  · intro x y he
    have h : x.1+horizontal t s=y.1.val := (Prod.mk.inj he).1
    have := y.1.isLt
    omega
  · intro x
    by_cases h : x.1 < horizontal t s
    · exact Or.inr ⟨(⟨x.1,h⟩,x.2),rfl⟩
    exact Or.inl ⟨(x.1-(horizontal t s),x.2),Prod.ext (Nat.sub_add_cancel (le_of_not_gt h)) rfl⟩
  · rintro ⟨k,p⟩
    let m := pay (coin t s) (fun i => (p i).val)
    change level (Horizon.take s (k+horizontal t s+1) + m) =
      1 + level (Horizon.take s (k+1) + m)
    have hh : Horizon.take s (k+horizontal t s+1) = Horizon.take s (k+1) + L := by
      have hh' := Nat.mul_div_cancel' two_dvd
      cases s <;> norm_num [Horizon.take,horizontal,UnitGap.wob] <;> omega
    rw [hh,add_right_comm,level_step]
  rintro ⟨k,p⟩
  change k+horizontal t s+1+(∑ i, (p i).val) =
    horizontal t s+(k+1+(∑ i, (p i).val))
  omega

def den (t : Data) (s : Bool) : BiPoly :=
  bn 1 0 * (bn 1 (horizontal t s) * ∏ i, bn 1 (radix t s i))
def top (t : Data) (s : Bool) : BiPoly :=
  (block t s).finiteNumerator + bn 1 (horizontal t s) * (face t s).finiteNumerator

omit sc in
lemma factor_ne (k : ℕ) : bn 1 k ≠ 0 := bn_nonzero _ _ (by omega)
lemma prod_ne (t : Data) (s : Bool) (S : Finset (Reg t)) :
    (∏ i ∈ S, bn 1 (radix t s i)) ≠ 0 :=
  prod_ne_zero_iff.mpr (fun _ _ => factor_ne _)
lemma den_ne (t : Data) (s : Bool) : den t s ≠ 0 :=
  mul_ne_zero (factor_ne _) (mul_ne_zero (factor_ne _) (prod_ne t s _))

lemma prod_degree (t : Data) (s : Bool) (S : Finset (Reg t)) :
    qdeg (∏ i ∈ S, bn 1 (radix t s i)) = ∑ i ∈ S, radix t s i := by
  induction S using Finset.induction_on with
  | empty => simp [qdeg]
  | @insert i S hi ih =>
    rw [prod_insert hi,sum_insert hi,qdeg_mul (factor_ne _) (prod_ne t s _),qdeg_bn,ih]

theorem den_degree (t : Data) (s : Bool) :
    qdeg (den t s) = horizontal t s + ∑ i, radix t s i := by
  rw [den,qdeg_mul (factor_ne _) (mul_ne_zero (factor_ne _) (prod_ne t s _)),
      qdeg_mul (factor_ne _) (prod_ne t s _),qdeg_bn,qdeg_bn,zero_add,prod_degree]

theorem clearing (t : Data) (s : Bool) (h : Counts t s) :
    Clearing (series false (body t s)) (top t s) (den t s) := by
  refine ⟨den_ne t s,?_⟩
  rw [series_eq t s h,den,Polynomial.coe_mul,Polynomial.coe_mul,mul_assoc,mul_assoc,
      remove,separate,mul_add,remove_k,mul_add,mul_left_comm _ (bn 1 (horizontal t s):GradedSeries),
      Levels.finite_clear,Levels.finite_clear,top,Polynomial.coe_add,Polynomial.coe_mul]

end Persist.Horizon.Corner
