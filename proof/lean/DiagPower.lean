import DiagPowerNewton

/-! The coefficient after an equal prefix is a signed factorial times
the difference of the next binomial sums. This computation uses the
actual integer coefficients of LowDiagonal.atoms. -/
noncomputable section
namespace Persist.Horizon.Audit.Diagonal
open PowerSeries
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 210000

namespace Newton

def binSum (l : List ℕ) (j : ℕ) : ℤ := (l.map fun d : ℕ => (d.choose j : ℤ)).sum

def mixed (l : List ℕ) (k r : ℕ) : ℤ :=
  (l.map fun d : ℕ => (d : ℤ)^k * (d.descFactorial r : ℤ)).sum

lemma desc_step (d r : ℕ) :
    (d.descFactorial (r+1) : ℤ) = ((d:ℤ)-r) * (d.descFactorial r : ℤ) := by
  rw [Nat.descFactorial_succ,Nat.cast_mul]
  by_cases e : r ≤ d
  · rw [Nat.cast_sub e]
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge e),Nat.cast_zero,mul_zero,mul_zero]

lemma mixed_succ (l : List ℕ) (k r : ℕ) :
    mixed l k (r+1) = mixed l (k+1) r - (r : ℤ)*mixed l k r := by
  induction l with
  | nil => simp [mixed]
  | cons d l ih =>
    have cons (s j : ℕ) : mixed (d::l) s j =
        (d:ℤ)^s*(d.descFactorial j : ℤ) + mixed l s j := by
      simp [mixed]
    rw [cons,cons,cons,ih,desc_step,pow_succ]
    ring

lemma mixed_first (l : List ℕ) (j : ℕ) :
    mixed l 0 j = (j.factorial:ℤ)*binSum l j := by
  induction l with
  | nil => simp [mixed,binSum]
  | cons d l ih =>
    change (d:ℤ)^0 * (d.descFactorial j:ℤ) + mixed l 0 j =
      (j.factorial:ℤ) * ((d.choose j:ℤ) + binSum l j)
    rw [pow_zero,one_mul,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,ih,mul_add]

/-- The zeroth moments may differ. At r=0 the coefficient of that
    potential lower term is zero, so no length condition is needed. -/
lemma triangular {l m : List ℕ} {n : ℕ} (g : equalMoments l m n)
    (k r : ℕ) (pos : 0 < k+r) (lim : k+r ≤ n+1) :
    mixed l k r - mixed m k r = moment l (k+r) - moment m (k+r) := by
  induction r generalizing k with
  | zero => simp [mixed,moment]
  | succ r ih =>
    have a := ih (k+1) (by omega) (by omega)
    have b : (r:ℤ)*(mixed l k r - mixed m k r)=0 := by
      by_cases h : k+r=0
      · rw [show r=0 by omega,Nat.cast_zero,zero_mul]
      rw [ih k (by omega) (by omega),g (k+r) (by omega) (by omega),sub_self,mul_zero]
    rw [mixed_succ,mixed_succ,show k+(r+1)=k+1+r by omega]
    linear_combination a - b

theorem choose_gap {l m : List ℕ} {n : ℕ} (g : equalMoments l m n) :
    moment l (n+1) - moment m (n+1) =
      ((n+1).factorial:ℤ) * (binSum l (n+1) - binSum m (n+1)) := by
  have e := triangular g 0 (n+1) (by omega) (by omega)
  rw [zero_add,mixed_first,mixed_first,←mul_sub] at e
  exact e.symm

end Newton
open Newton

theorem factorial_formula (l m : List ℕ) (n : ℕ)
    (h : ∀ i, i ≤ n → coeff i (atoms l) = coeff i (atoms m)) :
    coeff (n+1) (atoms l) - coeff (n+1) (atoms m) =
      (n.factorial:ℤ) * ((-1:ℤ)^n * (binSum l (n+1) - binSum m (n+1))) := by
  have g := (equivalence l m n).mp h
  apply mul_left_cancel₀ (by omega : ((n+1:ℕ):ℤ) ≠ 0)
  rw [Newton.step h g,choose_gap g,Nat.factorial_succ,Nat.cast_mul]
  ring

theorem factorial_obstruction (l m : List ℕ) (n : ℕ) (hn : 2 ≤ n)
    (h : ∀ i, i ≤ n → coeff i (atoms l) = coeff i (atoms m)) :
    1 < (n.factorial:ℤ) ∧
      (n.factorial:ℤ) ∣ coeff (n+1) (atoms l) - coeff (n+1) (atoms m) := by
  refine ⟨by exact_mod_cast Nat.one_lt_factorial.mpr hn,?_⟩
  rw [factorial_formula l m n h]
  exact dvd_mul_right _ _

theorem factorial_step (l m : List ℕ) (n : ℕ) (hn : 2 ≤ n)
    (h : ∀ i, i ≤ n → PowerSeries.coeff i (atoms l) = PowerSeries.coeff i (atoms m)) :
    (n.factorial : ℤ) ∣ PowerSeries.coeff (n+1) (atoms l) - PowerSeries.coeff (n+1) (atoms m) :=
  (factorial_obstruction l m n hn h).2

end Persist.Horizon.Audit.Diagonal
