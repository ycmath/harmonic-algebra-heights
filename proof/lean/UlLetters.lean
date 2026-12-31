import UkBase
import UlBuild

/-! The product of lane and unit factors is the symbolic word. -/
noncomputable section
namespace Persist.Horizon.Book
open Finset
open scoped Classical
set_option maxHeartbeats 2000000

def laneSeries (c : Shape) : PS :=
  den (c.a*c.q) c.q * p c.a * factor (block c) c.q

lemma pure_series (a : ℕ) (ha : 0 < a) : laneSeries (pure a) = p a := by
  simp only [laneSeries,pure,block,mul_one,Nat.sub_zero]
  rw [mul_right_comm,den_factor _ _ ha,one_mul]

def tilt : Bool → PS
  | false => p 2
  | true => 1 + mono 2 1 * p 1

variable [cap : Scale]

lemma letter_series (x : Letter) (h : permits x) :
    laneSeries (shape x) * p 1 ^ copies x = sym x := by
  by_cases h0 : x.2 = 0
  · have hs : shape x = pure x.1 := by simp [shape,pure,depth,copies,h0]
    rw [hs,pure_series _ (of_chain h.1).1]
    simp [copies,sym,h0]
  have hd := (h.2.resolve_left h0).1
  rw [laneSeries,size_block x h,if_neg h0,sym,if_neg h0]
  simp only [shape,depth,copies,h0,if_false,Nat.mul_add,Nat.mul_div_cancel' hd,
    mul_one,attach,step]
  ac_rfl

lemma auxiliary (l : Word) (h : legalWord l) :
    (∏ i : Lane (data l h), laneSeries (lane (data l h) i)) *
    (∏ j : Slots (data l h), laneSeries (pure ((data l h).w j))) = word l := by
  change (∏ i : Position l, laneSeries (lane (data l h) i)) *
    (∏ _j : Fin (Amount l), laneSeries (pure 1)) = word l
  simp only [lane_data,pure_series 1 (by decide),prod_const,card_univ,Fintype.card_fin]
  have hh : Amount l = ∑ i : Position l, copies (l.get i) := by
    unfold Amount Units
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
  rw [hh,←prod_pow_eq_pow_sum,←prod_mul_distrib,←prod_word]
  exact prod_congr rfl (fun i _ => letter_series _ (h.2 _ (l.get_mem i)))

theorem regular_series (l : Word) (h : legalWord l) (s : Bool) :
    (∏ i, laneSeries (coin (data l h) s i)) = p 1 ^ 2 * p (w s) * word l := by
  rw [Fintype.prod_option,Fintype.prod_option,Fintype.prod_option,Fintype.prod_sum_type]
  simp only [coin,pure_series 1 (by decide),pure_series (w s) (by cases s <;> decide),
    auxiliary l h,sq]
  ac_rfl

lemma packet_eq (l : Word) (h : legalWord l) (s : Bool) :
    packet s * word l = factor 1 0 *
      (tilt s * ∏ i, laneSeries (coin (data l h) s i)) := by
  rw [regular_series l h s]
  cases s <;> simp only [packet,straight,tilt,w,Bool.false_eq_true,if_false,if_true] <;> ac_rfl

lemma straight_eq (l : Word) (h : legalWord l) :
    straight * word l = ∏ i, laneSeries (coin (data l h) true i) :=
  (regular_series l h true).symm

end Persist.Horizon.Book
