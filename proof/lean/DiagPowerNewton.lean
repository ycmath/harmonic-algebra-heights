import LowDiagonal

/-! The Newton comparison over the integers. No bound on the length
of the lists is imposed, and zero dimensions are permitted. -/
noncomputable section
namespace Persist.Horizon.Audit.Diagonal.Newton
open PowerSeries Finset
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 210000

def moment (l : List ℕ) (k : ℕ) : ℤ := (l.map fun d : ℕ => (d : ℤ)^k).sum

def logDer (l : List ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun i => (-1 : ℤ)^i * moment l (i+1)

lemma coeff_logDer (l : List ℕ) (i : ℕ) :
    coeff i (logDer l) = (-1 : ℤ)^i * moment l (i+1) := coeff_mk _ _

lemma atom_cons (d : ℕ) (l : List ℕ) :
    atoms (d :: l) = (1 + C (d : ℤ) * X) * atoms l := by
  simp [atoms]

lemma atoms_at_zero (l : List ℕ) : coeff 0 (atoms l) = 1 := by
  rw [coeff_zero_eq_constantCoeff]
  induction l with
  | nil => simp [atoms]
  | cons d l ih => simp [atom_cons,ih]

lemma log_cons (d : ℕ) (l : List ℕ) :
    logDer (d :: l) = logDer [d] + logDer l := by
  apply PowerSeries.ext
  intro i
  simp [coeff_logDer,moment,mul_add]

lemma single (d : ℕ) :
    logDer [d] * (1 + C (d : ℤ) * X) = C (d : ℤ) := by
  rw [mul_add,mul_one,←mul_assoc]
  apply PowerSeries.ext
  intro i
  rw [map_add]
  cases i with
  | zero => simp [coeff_logDer,moment]
  | succ i =>
    rw [coeff_succ_mul_X,coeff_mul_C,coeff_logDer,coeff_logDer,coeff_succ_C]
    simp [moment]
    rw [pow_succ (-1:ℤ),pow_succ (d:ℤ) (i+1)]
    ring

lemma derivative_factor (d : ℕ) :
    derivative ℤ (1 + C (d:ℤ)*X) = C (d:ℤ) := by
  rw [map_add,Derivation.leibniz]
  simp

theorem logDer_times (l : List ℕ) :
    logDer l * atoms l = derivative ℤ (atoms l) := by
  induction l with
  | nil =>
    have he : logDer [] = 0 := by
      apply PowerSeries.ext
      intro n
      simp [coeff_logDer,moment]
    simp [atoms,he]
  | cons d l ih =>
    rw [log_cons,atom_cons,add_mul,←mul_assoc,single,
      mul_left_comm (logDer l),ih,Derivation.leibniz,derivative_factor]
    simp only [smul_eq_mul]
    ring

theorem identity (l : List ℕ) (n : ℕ) :
    ((n+1 : ℕ) : ℤ) * coeff (n+1) (atoms l) =
    (∑ i ∈ range n, (-1:ℤ)^i * moment l (i+1) * coeff (n-i) (atoms l)) +
      (-1:ℤ)^n * moment l (n+1) := by
  have he := congrArg (coeff n) (logDer_times l)
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,
    Nat.sub_self,atoms_at_zero,mul_one,coeff_derivative] at he
  simp only [coeff_logDer] at he
  rw [Nat.cast_add,Nat.cast_one,mul_comm]
  exact he.symm

def equalRows (l m : List ℕ) (n : ℕ) : Prop :=
  ∀ i, i ≤ n → coeff i (atoms l) = coeff i (atoms m)

def equalMoments (l m : List ℕ) (n : ℕ) : Prop :=
  ∀ i, 0 < i → i ≤ n → moment l i = moment m i

theorem step {l m : List ℕ} {n : ℕ} (h : equalRows l m n) (g : equalMoments l m n) :
    ((n+1 : ℕ) : ℤ) * (coeff (n+1) (atoms l) - coeff (n+1) (atoms m)) =
      (-1:ℤ)^n * (moment l (n+1) - moment m (n+1)) := by
  have he : (∑ i ∈ range n, (-1:ℤ)^i * moment l (i+1) * coeff (n-i) (atoms l)) =
      ∑ i ∈ range n, (-1:ℤ)^i * moment m (i+1) * coeff (n-i) (atoms m) := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [g _ (by omega) (by omega),h _ (by omega)]
  rw [mul_sub,identity,identity,he,mul_sub,add_sub_add_left_eq_sub]

theorem equivalence (l m : List ℕ) (n : ℕ) :
    equalRows l m n ↔ equalMoments l m n := by
  induction n with
  | zero =>
    constructor
    · intro _ i hi hj
      omega
    intro _ i hi
    rw [show i=0 by omega,atoms_at_zero,atoms_at_zero]
  | succ n ih =>
    constructor
    · intro h
      have low : equalRows l m n := fun i hi => h i (by omega)
      have g := ih.mp low
      intro i hi hj
      by_cases w : i ≤ n
      · exact g i hi w
      rw [show i=n+1 by omega]
      have e := step low g
      rw [h _ le_rfl,sub_self,mul_zero] at e
      exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left
        (pow_ne_zero _ (by decide : (-1:ℤ) ≠ 0)))
    intro g
    have low : equalMoments l m n := fun i hi hj => g i hi (by omega)
    have h := ih.mpr low
    intro i hi
    by_cases w : i ≤ n
    · exact h i w
    rw [show i=n+1 by omega]
    have e := step h low
    rw [g _ (by omega) le_rfl,sub_self,mul_zero] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by omega))

end Persist.Horizon.Audit.Diagonal.Newton
