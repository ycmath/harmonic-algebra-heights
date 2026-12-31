import UaData

/-! A complete q-block and the individual positions in its residue
have separate integral costs. The original definition uses natural
subtraction, so first verify exactness before rearranging the terms. -/
noncomputable section
namespace Persist.Horizon.Pack
open Finset
open scoped Classical
variable [cap : Scale]
set_option maxHeartbeats 1800000

lemma exact_bill (c : Shape) (h : OK c) (i : ℕ) :
    bill c i + c.W*(i/c.q) = c.a*i := by
  apply Nat.sub_add_cancel
  exact Nat.mul_le_mul h.2.2.1 (Nat.div_le_self ..)

lemma exact_block (c : Shape) (h : OK c) :
    block c + c.W = c.a*c.q :=
  Nat.sub_add_cancel (h.2.2.1.trans (Nat.le_mul_of_pos_right _ h.2.1))

theorem normal (c : Shape) (h : OK c) (i : ℕ) :
    bill c i = block c*(i/c.q) + c.a*(i%c.q) := by
  apply Nat.add_right_cancel (m:=c.W*(i/c.q))
  rw [exact_bill c h,add_right_comm (block c * _),←Nat.add_mul,exact_block c h,
    Nat.mul_assoc,←Nat.mul_add,Nat.div_add_mod]

theorem ge (c : Shape) (h : OK c) (i : ℕ) : i ≤ 2*bill c i := by
  have hh : c.q ≤ 2 * block c := by
    have := h.2.2.2.2
    have := h.2.2.2.1.1
    omega
  rw [normal c h,mul_add,←mul_assoc,←mul_assoc]
  exact (Nat.div_add_mod i c.q).symm.le.trans (Nat.add_le_add
    (Nat.mul_le_mul_right _ hh) (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) h.1.1)))

theorem mono (c : Shape) (h : OK c) : Monotone (bill c) := by
  apply monotone_nat_of_le_succ
  intro i
  have hd : (i+1)/c.q ≤ i/c.q+1 := by
    rw [←Nat.add_div_right _ h.2.1]
    exact Nat.div_le_div_right (Nat.add_le_add_left h.2.1 _)
  have hw := Nat.mul_le_mul_left c.W hd
  rw [Nat.mul_succ] at hw
  have h0 := exact_bill c h i
  have h1 := exact_bill c h (i+1)
  rw [Nat.mul_succ] at h1
  have := h.2.2.1
  omega

theorem subadd (c : Shape) (h : OK c) (i j : ℕ) :
    bill c (i+j) ≤ bill c i + bill c j := by
  have hd : i/c.q + j/c.q ≤ (i+j)/c.q := by
    rw [Nat.le_div_iff_mul_le h.2.1,Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self ..) (Nat.div_mul_le_self ..)
  have hw := Nat.mul_le_mul_left c.W hd
  rw [Nat.mul_add] at hw
  have h0 := exact_bill c h i
  have h1 := exact_bill c h j
  have h2 := exact_bill c h (i+j)
  rw [Nat.mul_add] at h2
  omega

theorem step (c : Shape) (h : OK c) (i : ℕ) :
    bill c (i+period c) = bill c i + L := by
  have hp : 0 < c.q := h.2.1
  rw [normal c h,normal c h,period,Nat.add_mul_div_left _ _ hp,
    Nat.add_mul_mod_self_left,Nat.mul_add,Nat.mul_div_cancel' h.2.2.2.1.2.1]
  omega

lemma block_split (c : Shape) (h : OK c) (x r : ℕ) (hr : r < c.q) :
    bill c (c.q*x+r) = block c*x + c.a*r := by
  rw [normal c h,add_comm (c.q*x),Nat.add_mul_div_left _ _ h.2.1,
    Nat.add_mul_mod_self_left,Nat.div_eq_of_lt hr,Nat.mod_eq_of_lt hr,zero_add]

end Persist.Horizon.Pack
