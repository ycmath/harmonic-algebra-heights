import Atlas

/-! Directly on Twelve.Data. No divisibility chain is required.
A regular period measures the asymptotic slope of the exact
integer cost. The horizontal slope is strict at positive exponent
in the tilted orientation, and exact in the straight orientation. -/
noncomputable section
namespace Persist.Twelve.LegacyChart
open GeoJoin Harmonic MvPolynomial Finset
open Persist.Horizon.Audit.Cone
open scoped Classical
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000

def seedE (t : Data) (s : Bool) : Ax t → ℕ
  | none => Corner.horizontal t s
  | some i => Corner.radix t s i

def seedJ (t : Data) (s : Bool) : Finset (Ax t) :=
  if s then {none} else ∅

lemma seed_pos (t : Data) (s : Bool) (i : Ax t) : 0 < seedE t s i := by
  cases i with
  | none => exact Corner.hor_pos t s
  | some i => exact Corner.rad_pos t s i

lemma period_estimate (c : Shape) (h : OK c) (i : ℕ) :
    i*12 ≤ bill c i * period c := by
  have hu : block c ≤ c.a*c.q := by
    have := Pack.exact_block c h
    omega
  have hb : i * block c ≤ bill c i * c.q := by
    rw [Pack.normal c h]
    calc
      i * block c = (c.q*(i/c.q) + i%c.q)*block c := by rw [Nat.div_add_mod]
      _ ≤ c.q*(i/c.q)*block c + (i%c.q)*(c.a*c.q) := by
        rw [add_mul]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hu) _
      _ = _ := by ring
  have e := Nat.mul_le_mul_right (12 / block c) hb
  rwa [Nat.mul_assoc,Nat.mul_div_cancel' h.2.2.2.1.2,Nat.mul_assoc] at e

lemma regular_weight (t : Data) (s : Bool) (i : Reg t) (k : ℕ) :
    (k : ℚ) / (Corner.radix t s i : ℚ) * (12:ℚ) ≤ (bill (coin t s i) k:ℚ) := by
  have pos : (0:ℚ) < Corner.radix t s i := by exact_mod_cast Corner.rad_pos t s i
  rw [div_mul_eq_mul_div,div_le_iff₀ pos,Corner.radix]
  exact_mod_cast period_estimate _ (coin_ok t s i) k

lemma horizontal_weight (t : Data) (s : Bool) (k : ℕ) :
    (k:ℚ) / (Corner.horizontal t s : ℚ) * (12:ℚ) ≤ (Twelve.take s k:ℚ) ∧
    (s=true → 0<k → (k:ℚ) / (Corner.horizontal t s : ℚ) * (12:ℚ) <
      (Twelve.take s k:ℚ)) := by
  cases s with
  | false =>
    have pos : (0:ℚ) < Corner.horizontal t false := by exact_mod_cast Corner.hor_pos t false
    refine ⟨?_,by simp⟩
    rw [div_mul_eq_mul_div,div_le_iff₀ pos]
    change _ ≤ ((2*k:ℕ):ℚ) * ((12/2:ℕ):ℚ)
    have eq : k*12 = 2*k*(12/2) := by
      rw [Nat.mul_comm 2 k,Nat.mul_assoc,show 2*(12/2:ℕ)=12 by decide]
    exact_mod_cast eq.le
  | true =>
    have pos : (0:ℚ)<12 := by norm_num
    rw [Corner.horizontal,if_pos rfl,show ((12:ℕ):ℚ)=12 by norm_num,div_mul_cancel₀ _ pos.ne',Twelve.take,if_pos rfl,UnitGap.wob]
    by_cases h : k=0
    · subst k; simp
    rw [if_neg h,Nat.cast_add,Nat.cast_one]
    constructor
    · linarith
    intro _ _
    linarith

lemma seed_estimate (t : Data) (s : Bool) (v : Label t) (n : ℕ)
    (h : charge t s v ≤ 12*n) :
    energy (seedE t s) (tag t v) ≤ (n:ℚ) ∧
      (energy (seedE t s) (tag t v) = (n:ℚ) → ∀ i ∈ seedJ t s, tag t v i = 0) := by
  have hl : (0:ℚ) < 12 := by norm_num
  have ht : (Twelve.take s (v none):ℚ) + (pay (coin t s) (v ∘ some):ℚ) ≤ (n:ℚ)*12 := by
    rw [mul_comm]
    unfold charge at h
    exact_mod_cast h
  have hr :
      (∑ i, (v (some i):ℚ) / (Corner.radix t s i:ℚ)) * 12 ≤
        (pay (coin t s) (v ∘ some):ℚ) := by
    rw [Finset.sum_mul,pay,Nat.cast_sum]
    apply Finset.sum_le_sum
    intro i _
    exact regular_weight t s i _
  have hs :
      energy (seedE t s) (tag t v) * 12 =
        (v none:ℚ) / (Corner.horizontal t s:ℚ) * 12 +
          (∑ i, (v (some i):ℚ) / (Corner.radix t s i:ℚ)) * 12 := by
    rw [energy,Fintype.sum_option,add_mul]
    rfl
  obtain ⟨hh,hx⟩ := horizontal_weight t s (v none)
  refine ⟨(mul_le_mul_iff_left₀ hl).mp (by rw [hs];exact (add_le_add hh hr).trans ht),?_⟩
  intro e i hi
  obtain ⟨htilt,rfl⟩ : s=true ∧ i=none := by
    cases s <;> simp [seedJ] at hi ⊢
    exact hi
  change v none=0
  by_contra hv
  have lt := (add_lt_add_of_lt_of_le (hx htilt (Nat.pos_of_ne_zero hv)) hr).trans_le ht
  rw [←hs,e] at lt
  exact (lt_irrefl _ lt)

end Persist.Twelve.LegacyChart
