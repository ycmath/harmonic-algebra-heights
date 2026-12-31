import UaData

/-! Scales for the signed corrections. The index k counts high switches.
The affected height is k+1. -/
namespace Persist.Horizon.Range

def K (h : ℕ) := 48*(h+2)
def minimal (h : ℕ) := 6*K h^(4*h+9)
class Stretch where
  extra : ℕ

instance (priority := low) basic : Stretch := ⟨0⟩

def cap [z : Stretch] (h : ℕ) := minimal h*(z.extra+1)

theorem min_le [Stretch] (h : ℕ) : minimal h ≤ cap h :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem min_dvd [Stretch] (h : ℕ) : minimal h ∣ cap h :=
  dvd_mul_right _ _
def A (h k : ℕ) := 6*K h^(k+1)
def B (h k : ℕ) := 6*K h^(2*h+3-k)

def band [Stretch] (h k j : ℕ) : Prop :=
  if k=0 then cap h/6 ≤ j ∧ j ≤ cap h-1
  else cap h/(3*A h (k-1)) ≤ j ∧ j ≤ (k+1)*cap h + ((k+1)*cap h)/B h (k-1)

theorem K_big (h : ℕ) : 96 ≤ K h := by unfold K;omega
theorem K_pos (h : ℕ) : 0 < K h := by unfold K;omega
theorem min_pos (h : ℕ) : 0 < minimal h := by
  have := K_pos h
  unfold minimal
  positivity
theorem cap_pos [Stretch] (h : ℕ) : 0 < cap h := (min_pos h).trans_le (min_le h)
theorem A_pos (h k : ℕ) : 0 < A h k := by
  have := K_pos h
  unfold A
  positivity
theorem B_pos (h k : ℕ) : 0 < B h k := by
  have := K_pos h
  unfold B
  positivity

theorem six_cap [Stretch] (h : ℕ) : 6 ∣ cap h := dvd_trans (dvd_mul_right _ _) (min_dvd h)
theorem six_A (h k : ℕ) : 6 ∣ A h k := dvd_mul_right _ _
theorem six_B (h k : ℕ) : 6 ∣ B h k := dvd_mul_right _ _

theorem cap_big [Stretch] (h : ℕ) : 12 ≤ cap h := by
  apply le_trans _ (min_le h)
  have hp : K h ^ 1 ≤ K h ^ (4*h+9) :=
    Nat.pow_le_pow_right (K_pos h) (by omega)
  rw [pow_one] at hp
  unfold minimal
  have := K_big h
  omega

theorem A_step (h k : ℕ) : A h (k+1) = A h k * K h := by
  unfold A
  rw [pow_succ (K h) (k+1),mul_assoc]

theorem B_step (h k : ℕ) (hk : k ≤ h) : B h k = B h (k+1) * K h := by
  unfold B
  rw [mul_assoc,←pow_succ,show 2*h+3-(k+1)+1=2*h+3-k by omega]

theorem A_prev (h k : ℕ) (hk : 0 < k) : A h k = A h (k-1)*K h := by
  simpa only [Nat.sub_add_cancel hk] using A_step h (k-1)
theorem B_prev (h k : ℕ) (hp : 0 < k) (hk : k ≤ h) :
    B h (k-1) = B h k*K h := by
  simpa only [Nat.sub_add_cancel hp] using B_step h (k-1) (by omega)

theorem A_prev_dvd (h k : ℕ) (hk : 0 < k) : A h (k-1) ∣ A h k :=
  ⟨K h,A_prev h k hk⟩
theorem B_dvd_prev (h k : ℕ) (hp : 0 < k) (hk : k ≤ h) : B h k ∣ B h (k-1) :=
  ⟨K h,B_prev h k hp hk⟩

end Persist.Horizon.Range
