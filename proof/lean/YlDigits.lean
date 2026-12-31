import YlBound

/-! A signed sum of powers of the radix is zero only if each digit
vanishes, provided each signed digit has absolute value strictly below
the radix. The statement concerns a zero test, not uniqueness for all
balanced representations. -/
noncomputable section
namespace Persist.Twelve.Read
open GeoJoin Harmonic Finset
open scoped Classical
set_option maxHeartbeats 1800000

lemma unpack (m : ℕ) (f : ℕ → ℤ) (hb : ∀ i, (f i).natAbs < radix)
    (he : (∑ i ∈ range m, f i * (radix:ℤ)^i) = 0) :
    ∀ i, i < m → f i=0 := by
  induction m generalizing f with
  | zero => intro i h;omega
  | succ m ih =>
    let T : ℤ := ∑ i ∈ range m, f (i+1) * (radix:ℤ)^i
    have ht : T * radix + f 0 = 0 := by
      rw [sum_range_succ'] at he
      simp only [pow_zero,mul_one,pow_succ,←mul_assoc,←sum_mul] at he
      exact he
    have hd : (radix:ℤ) ∣ f 0 := by
      refine ⟨-T,?_⟩
      linear_combination ht
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (hb 0)
    rw [hz,add_zero] at ht
    have hq : T=0 := (mul_eq_zero.mp ht).resolve_right (by unfold radix;norm_num)
    rintro (_|i) hi
    · exact hz
    exact ih (fun k => f (k+1)) (fun k => hb (k+1)) hq i (by omega)

lemma packed (l : List (Data × ℤ)) (n m : ℕ) (J : ℕ → ℕ) :
    (∑ i ∈ range m, Join.balance l n (J i)*(radix:ℤ)^i) =
      (l.map fun z => z.2 * (∑ i ∈ range m, Join.inc z.1 n (J i)*(radix:ℤ)^i)).sum := by
  induction l with
  | nil => simp [Join.balance]
  | cons z l ih =>
    have hx (j : ℕ) : Join.balance (z :: l) n j =
        z.2*Join.inc z.1 n j + Join.balance l n j := by simp [Join.balance]
    simp only [hx,add_mul,sum_add_distrib,ih,List.map_cons,List.sum_cons,
      mul_sum,←mul_assoc]

lemma packed_head (l : List (Data × ℤ)) :
    (∑ i ∈ range 13, Join.balance l 1 i * (radix:ℤ)^i) =
      (l.map fun z => z.2 * ((head z.1 true:ℤ) - head z.1 false)).sum := by
  rw [packed l 1 13 (fun i => i)]
  simp only [Join.inc,sub_mul,sum_sub_distrib,head,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]

lemma no_right (t : Data) (n j : ℕ) (hn : 2 ≤ n) :
    Join.inc t n j = (genCount (body t true) n j : ℤ) := by
  rw [Join.inc,counted_gen t false,Factors.none_R _ _ _ hn,Nat.cast_zero,sub_zero]

lemma packed_tail (l : List (Data × ℤ)) :
    (∑ i ∈ range 18, Join.balance l 2 (23-i) * (radix:ℤ)^i) =
      (l.map fun z => z.2 * (tail z.1:ℤ)).sum := by
  rw [packed l 2 18 (fun i => 23-i)]
  simp only [no_right _ 2 _ (by decide),tail,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]

end Persist.Twelve.Read
