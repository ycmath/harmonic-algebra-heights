import UaForms
import UcGeometry

/-! The closed count as a filtration on a horizontal index and the
remaining (weighted) exponents. All periods have cost exactly L. -/
noncomputable section
namespace Persist.Horizon.Corner
open GeoJoin Finset Reeve Polynomial Partners Growth
open scoped Classical
variable [sc : Scale]
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 190000

abbrev Vec (t : Data) := Reg t → ℕ
abbrev Pair (t : Data) := ℕ × Vec t
def radix (t : Data) (s : Bool) (i : Reg t) := period (coin t s i)
def horizontal (_t : Data) (s : Bool) := if s then L else L/2
abbrev Edge (t : Data) (s : Bool) := (i : Reg t) → Fin (radix t s i)
abbrev Strip (t : Data) (s : Bool) := ℕ × Edge t s
abbrev Block (t : Data) (s : Bool) := Fin (horizontal t s) × Edge t s

lemma rad_pos (t : Data) (s : Bool) (i : Reg t) : 0 < radix t s i := by
  have h := coin_ok t s i
  exact Nat.mul_pos h.2.1 (Nat.div_pos (Nat.le_of_dvd L_pos h.2.2.2.1.2.1) h.2.2.2.1.1)

lemma hor_pos (t : Data) (s : Bool) : 0 < horizontal t s := by
  cases s
  · exact Nat.div_pos (le_trans (by decide : 2 ≤ 12) L_big) (by decide)
  exact L_pos

/-- First possible height at cost n, independent of the period lengths. -/
def level (n : ℕ) := (n+(L-1))/L

lemma level_le (n m : ℕ) : level n ≤ m ↔ n ≤ L*m := by
  have := L_pos
  rw [level,←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul L_pos,Nat.succ_mul,mul_comm m]
  omega

lemma level_step (n : ℕ) : level (n+L) = 1+level n := by
  rw [level,level,add_right_comm n,Nat.add_div_right _ L_pos,add_comm 1]

lemma level_full (n : ℕ) : level (L*n) = n := by
  induction n with
  | zero =>
    have := L_pos
    rw [level,Nat.mul_zero,zero_add,Nat.div_eq_of_lt (by omega)]
  | succ n ih => rw [Nat.mul_succ,level_step,ih,add_comm 1]

lemma level_next (n : ℕ) : level (L*n+1) = n+1 := by
  have := L_pos
  rw [level,add_assoc,show 1+(L-1)=L by omega,←Nat.mul_succ,Nat.mul_div_cancel_left _ L_pos]

def ord (t : Data) (v : Pair t) := v.1 + size v.2
def fee (t : Data) (s : Bool) (v : Pair t) :=
  level (Horizon.take s v.1 + pay (coin t s) v.2)

lemma fee_le (t : Data) (s : Bool) (v : Pair t) (n : ℕ) :
    fee t s v ≤ n ↔ Horizon.take s v.1 + pay (coin t s) v.2 ≤ L*n := by
  exact level_le _ _

def rows (t : Data) (s : Bool) : Levels (Pair t) where
  cost := fee t s
  ord := ord t
  finite n := by
    have hv (x : {v : Pair t // fee t s v ≤ n}) :
        x.val.1 < 2*(L*n)+1 ∧ ∀ i, x.val.2 i < 2*(L*n)+1 := by
      have hx := (fee_le t s x.val n).mp x.property
      have hy : x.val.1 ≤ Horizon.take s x.val.1 := by
        unfold Horizon.take UnitGap.wob;split_ifs <;> omega
      refine ⟨by omega,?_⟩
      intro i
      have h0 := Pack.ge (coin t s i) (coin_ok t s i) (x.val.2 i)
      have h1 : bill (coin t s i) (x.val.2 i) ≤ pay (coin t s) x.val.2 :=
        single_le_sum (f:=fun j => bill (coin t s j) (x.val.2 j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega
    let f (x : {v : Pair t // fee t s v ≤ n}) : Fin (2*(L*n)+1) × (Reg t → Fin (2*(L*n)+1)) :=
      (⟨x.val.1,(hv x).1⟩,fun i => ⟨x.val.2 i,(hv x).2 i⟩)
    apply Set.finite_coe_iff.mp
    refine Finite.of_injective f ?_
    intro x y e
    have h := Prod.mk.inj e
    exact Subtype.ext (Prod.ext (congrArg Fin.val h.1)
      (funext fun i => congrArg Fin.val (congrFun h.2 i)))

def asPair (t : Data) : Label t ≃ Pair t where
  toFun v := (v none,v ∘ some)
  invFun x := fun i => i.elim x.1 x.2
  left_inv v := by funext i;cases i <;> rfl
  right_inv _ := rfl

lemma series_eq (t : Data) (s : Bool) (h : Counts t s) :
    series false (body t s) = (rows t s).gen := by
  rw [closed]
  ext n j
  let T := rows t s
  have he : Nat.card (Labels t s n j) =
      #((T.bag n).filter (fun v => ord t v=j)) := by
    let U := (T.bag n).filter (fun v => ord t v=j)
    rw [← Fintype.card_coe U,← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    refine Equiv.subtypeEquiv (asPair t) ?_
    intro v
    change _ ↔ asPair t v ∈ U
    unfold U
    rw [mem_filter,Levels.mem_bag]
    change _ ↔ fee t s (asPair t v) ≤ n ∧ ord t (asPair t v)=j
    rw [fee_le]
    have hh : size v = ord t (asPair t v) := Fintype.sum_option v
    rw [hh]
    rfl
  rw [h n j,he,Levels.gen,PowerSeries.coeff_mk,Levels.row,
    Polynomial.finset_sum_coeff,card_filter]
  simp [rows,T,Polynomial.coeff_X_pow,eq_comm]

end Persist.Horizon.Corner
