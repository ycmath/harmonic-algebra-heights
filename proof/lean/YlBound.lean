import YaPack

/-! Every exponent in the first two rows is at most 24. The Data
constraint limits the ambient dimension to 12. These two bounds apply
to every actual algebra in a signed trade, without estimating ranks
from incomplete profile tables. -/
noncomputable section
namespace Persist.Twelve.Read
open GeoJoin Harmonic Finset
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000

lemma ambient (t : Data) : Fintype.card (Ax t) ≤ 12 := by
  have ha : t.k ≤ ∑ i,t.a i := by
    have h : (∑ _i : Lane t,1) ≤ ∑ i,t.a i := sum_le_sum (fun i _ => (t.ok i).1.1)
    simpa [Lane] using h
  have hb : (t.l:ℤ) ≤ ∑ j,(t.w j:ℤ) := by
    have h : (∑ _j : Slots t,(1:ℤ)) ≤ ∑ j,(t.w j:ℤ) :=
      sum_le_sum fun j _ => Int.ofNat_le.mpr (t.aux j).1
    simpa [Slots] using h
  rw [Geometry.total_W] at hb
  have hl := hb.trans (sum_le_sum (fun i _ => Int.ofNat_le.mpr (Geometry.W_le t i)))
  rw [←Nat.cast_sum,t.total] at hl
  simp only [Ax,Reg,Rest,Lane,Slots,Fintype.card_option,Fintype.card_sum,Fintype.card_fin]
  have := t.total
  omega

lemma bounded (t : Data) (s : Bool) (n j : ℕ) (hn : n ≤ 2) :
    genCount (body t s) n j ≤ 25^12 := by
  have hv (v : Fresh t s n j) (i : Ax t) : v.val i < 25 := by
    have he : v.val i ≤ size v.val :=
      single_le_sum (f:=v.val) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have := charge_ge t s v.val
    have := v.property.1
    omega
  let f (v : Fresh t s n j) : Ax t → Fin 25 := fun i => ⟨v.val i,hv v i⟩
  have hi : Function.Injective f := by
    intro x y he
    exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun he i))
  letI := Fintype.ofFinite (Fresh t s n j)
  rw [counted_gen,Nat.card_eq_fintype_card]
  refine (Fintype.card_le_of_injective f hi).trans ?_
  rw [Fintype.card_fun,Fintype.card_fin]
  exact Nat.pow_le_pow_right (by decide) (ambient t)

lemma bounded_inc (t : Data) (n j : ℕ) (hn : n≤2) :
    (Join.inc t n j).natAbs ≤ 25^12 := by
  have := bounded t true n j hn
  have := bounded t false n j hn
  unfold Join.inc
  omega

lemma norm_balance (l : List (Data × ℤ)) (n j : ℕ) (hn : n ≤ 2) :
    (Join.balance l n j).natAbs ≤ Join.mass l * 25^12 := by
  induction l with
  | nil => simp [Join.balance,Join.mass]
  | cons z l ih =>
    have hx : Join.balance (z :: l) n j =
       z.2*Join.inc z.1 n j + Join.balance l n j := by simp [Join.balance]
    have hm : Join.mass (z :: l) = z.2.natAbs*(4+z.1.k+z.1.l) + Join.mass l :=
      by simp [Join.mass]
    rw [hx,hm,add_mul]
    refine (Int.natAbs_add_le ..).trans (Nat.add_le_add ?_ ih)
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (by omega)) (bounded_inc z.1 _ _ hn)

theorem safe (l : List (Data × ℤ)) (hm : Join.mass l < 1000000)
    (n j : ℕ) (hn : n ≤ 2) : (Join.balance l n j).natAbs < radix := by
  refine (norm_balance l n j hn).trans_lt ?_
  exact (Nat.mul_le_mul_right _ hm.le).trans_lt (by unfold radix;decide)

end Persist.Twelve.Read
