import UfBase

/-! Split a slack term by distributing the regular exponents first.
    Two spare unit positions cover the two possible start-up costs.
    An exact L-packet also splits off regardless of the first exponent. -/
noncomputable section
namespace Persist.Horizon.Factors
open GeoJoin Finset
open scoped Classical
variable [sc : Scale]
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 200000

variable (t : Data)

omit sc in
lemma allocate (i a b : ℕ) (h : i+2≤a+b) :
    ∃ x y : ℕ, x+y=i ∧ take true x ≤ a ∧ take true y ≤ b := by
  let x := min i (a-1)
  refine ⟨x,i-x,Nat.add_sub_of_le (min_le_left ..),?_,?_⟩ <;>
    simp only [take,if_true,UnitGap.wob,x] <;> split_ifs <;> omega

lemma has_packet {n : ℕ} (hn : 2≤n) (v : Label t)
    (hc : charge t true v ≤ L*n) (hp : hit (coin t true) (rest t v)) :
    broken t true n v := by
  obtain ⟨u,w,hw,he,ht⟩ := hp
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  rw [amount,←ht,he,Nat.mul_succ] at hc
  refine ⟨1,m,by decide,by omega,by omega,combine t 0 u,combine t (v none) w,?_,?_,?_⟩
  · rw [amount,combine_none,rest_combine,he,Nat.mul_one]
    simp [take,UnitGap.wob]
  · rw [amount,combine_none,rest_combine];omega
  rw [combine_add,zero_add,hw,recombine]

lemma loose {n : ℕ} (hn : 2≤n) (v : Label t)
    (h : v none+2+pay (coin t true) (rest t v) ≤ L*n) :
    broken t true n v := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  obtain ⟨u,w,he,hu,hw,ht⟩ := Pack.cut _ (coin_ok t true) (rest t v) m (by omega) ((Nat.le_add_left _ _).trans h)
  rw [←ht,Nat.mul_succ] at h
  obtain ⟨i,j,hx,hi,hj⟩ := allocate (v none) (L-pay (coin t true) u)
    (L*m-pay (coin t true) w) (by omega)
  refine ⟨1,m,by decide,by omega,by omega,combine t i u,combine t j w,?_,?_,?_⟩
  · rw [amount,combine_none,rest_combine,Nat.mul_one];omega
  · rw [amount,combine_none,rest_combine];omega
  rw [combine_add,hx,he,recombine]

lemma must_fill {n : ℕ} (hn : 2≤n) (v : Label t)
    (hc : charge t true v ≤ L*n) (hb : ¬broken t true n v) :
    pay (coin t true) (rest t v) < L ∧ 0 < v none ∧
      v none+1+pay (coin t true) (rest t v) = L*n := by
  have hp := mt (has_packet t hn v hc) hb
  have hq := Pack.bound _ (coin_ok t true) (rest t v) (chain_coin t) hp
  have hL := L_pos
  have hnL := Nat.mul_le_mul_left L hn
  rw [Nat.mul_two] at hnL
  have hd := mt (loose t hn v) hb
  rw [amount,take,if_pos rfl,UnitGap.wob] at hc
  refine ⟨hq,?_,?_⟩ <;> split_ifs at hc <;> omega

end Persist.Horizon.Factors
