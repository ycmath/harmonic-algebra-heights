import LegacyGrammar

/- Adapted from P10 v0.9 WeCost to the non-chain Twelve.Data. -/
/-! In the last residue of a full period the quotient and the remainder
are both maximal. Earlier ties in the cost function cause no ties here.
Here q ≤ block. -/
noncomputable section
namespace Persist.Twelve.Corner
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 210000

theorem final_strict (c : Shape) (h : OK c) {i : ℕ} (hi : i<period c-1) :
    Twelve.bill c i < Twelve.bill c (period c-1) := by
  let m := 12 / Twelve.block c
  have hq : 0<c.q := h.2.1
  have hm : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by decide) h.2.2.2.1.2) h.2.2.2.1.1
  have e : period c-1 = c.q*(m-1)+(c.q-1) := by
    change c.q*m-1=_
    have h₀ := Nat.le_mul_of_pos_right c.q hm
    rw [Nat.mul_sub,Nat.mul_one]
    omega
  have hd : i/c.q < m := by
    rw [Nat.div_lt_iff_lt_mul hq,Nat.mul_comm m]
    change i < period c
    omega
  have hr := Nat.mod_lt i hq
  have he := Nat.div_add_mod i c.q
  rw [Pack.normal c h,e,Pack.block_split c h _ _ (by omega)]
  by_cases h₁ : i/c.q=m-1
  · have h₂ : i%c.q<c.q-1 := by
      rw [h₁] at he
      omega
    rw [h₁]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h₂ h.1.1) _
  exact Nat.add_lt_add_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left (by omega : i/c.q < m-1) h.2.2.2.1.1)
    (Nat.mul_le_mul_left _ (by omega))

def weight (t : Data) (s : Bool) (p : Edge t s) : ℕ :=
  pay (coin t s) (fun i => (p i).val)

lemma weight_end (t : Data) (s : Bool) : weight t s (endPoint t s)=bill t s := rfl

lemma edge_le (t : Data) (s : Bool) (p : Edge t s) (i : Reg t) :
    Twelve.bill (coin t s i) (p i).val ≤
      Twelve.bill (coin t s i) (radix t s i-1) := by
  have := (p i).isLt
  exact Pack.mono _ (coin_ok t s i) (by omega)

theorem weight_le (t : Data) (s : Bool) (p : Edge t s) :
    weight t s p ≤ bill t s := sum_le_sum (s:=univ) (fun i _ => edge_le t s p i)

theorem weight_eq (t : Data) (s : Bool) (p : Edge t s) (h : bill t s ≤ weight t s p) :
    p = endPoint t s := by
  have eq := (weight_le _ _ p).antisymm h
  have h₀ := (sum_eq_sum_iff_of_le
    (s:=univ) (fun i _ => edge_le t s p i)).mp eq
  funext i
  apply Fin.ext
  change (p i).val=radix t s i-1
  have he := h₀ i (mem_univ _)
  have hi := (p i).isLt
  by_contra hn
  exact (final_strict _ (coin_ok t s i) (by
    change (p i).val<radix t s i-1
    omega)).ne he

lemma total_straight (t : Data) :
    (∑ i,deficit (coin t false i))+3=12 := by
  simp only [Reg,Rest,Fintype.sum_option,Fintype.sum_sum_type]
  change 1+(1+(3+((∑ i : Lane t,deficit (lane t i))+
      ∑ j : Slots t,deficit (Twelve.pure (t.w j)))))+3=12
  have h (j : Slots t) : deficit (Twelve.pure (t.w j))=t.w j := by
    simp [deficit,Twelve.pure]
  simp_rw [h]
  rw [aux_sum]

theorem bill_straight (t : Data) :
    bill t false + 12 = 12 * Fintype.card (Reg t) + 3 := by
  have e : bill t false + (∑ i,deficit (coin t false i)) = ∑ _ : Reg t,(12:ℕ) := by
    rw [bill,pay,←sum_add_distrib]
    exact sum_congr rfl fun i _ => endpoint _ (coin_ok t false i)
  rw [sum_const,card_univ,smul_eq_mul,Nat.mul_comm] at e
  have := total_straight t
  omega

end Persist.Twelve.Corner
