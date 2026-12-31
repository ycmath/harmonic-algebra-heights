import UjRange

/-! The scales have exact divisibility and ample room for the probes. -/
namespace Persist.Horizon.Range
set_option maxHeartbeats 2000000

theorem rho_six {ρ : ℕ} (hr : ρ=2 ∨ ρ=3) : ρ ∣ 6 := by
  rcases hr with rfl|rfl <;> decide

theorem six_K (h : ℕ) : 6 ∣ K h :=
  dvd_trans (by decide : 6 ∣ 48) (dvd_mul_right _ _)

theorem A_K_B (h k : ℕ) (hk : k ≤ h) : A h k * K h ∣ B h k := by
  rw [←A_step]
  unfold A B
  exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (by omega))

theorem B_K_cap [Stretch] (h k : ℕ) : B h k * K h ∣ cap h := by
  apply dvd_trans _ (min_dvd h)
  unfold B minimal
  rw [mul_assoc,←pow_succ]
  exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (by omega))

theorem rho_A_B (h k ρ : ℕ) (hk : k ≤ h) (hr : ρ=2 ∨ ρ=3) :
    ρ * A h k ∣ B h k := by
  rw [mul_comm]
  exact dvd_trans (Nat.mul_dvd_mul_left _ (dvd_trans (rho_six hr) (six_K h))) (A_K_B h k hk)

theorem A_dvd_B (h k : ℕ) (hk : k ≤ h) : A h k ∣ B h k :=
  dvd_trans (dvd_mul_right _ _) (A_K_B h k hk)

theorem two_B_cap [Stretch] (h k : ℕ) : 2 * B h k ∣ cap h := by
  rw [mul_comm]
  exact dvd_trans (Nat.mul_dvd_mul_left _
    (dvd_trans (by decide : 2 ∣ 6) (six_K h))) (B_K_cap h k)

theorem B_dvd_cap [Stretch] (h k : ℕ) : B h k ∣ cap h :=
  dvd_trans (dvd_mul_right _ _) (B_K_cap h k)

theorem A_dvd_cap [Stretch] (h k : ℕ) (hk : k ≤ h) : A h k ∣ cap h :=
  dvd_trans (A_dvd_B h k hk) (B_dvd_cap h k)

theorem A_big (h k : ℕ) : 24 ≤ A h k := by
  have hp : K h ^ 1 ≤ K h ^ (k+1) :=
    Nat.pow_le_pow_right (K_pos h) (by omega)
  rw [pow_one] at hp
  unfold A
  have := K_big h
  omega

theorem A_safe (h k : ℕ) (hk : k ≤ h) : (6*k+8) * A h k ≤ B h k := by
  have h1 : 6*k+8 ≤ K h := by unfold K;omega
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ h1).trans
    (Nat.le_of_dvd (B_pos h k) (A_K_B h k hk))

theorem B_lt_cap [Stretch] (h k : ℕ) : 2*B h k < cap h := by
  have h1 := Nat.le_of_dvd (cap_pos h) (B_K_cap h k)
  have h2 := Nat.mul_le_mul_left (B h k) (K_big h)
  have := B_pos h k
  omega

theorem cap_wide [Stretch] (h k : ℕ) : 10*B h k*B h k ≤ cap h := by
  let d := 2*h+3-k
  have h60 : 60 ≤ K h := le_trans (by decide) (K_big h)
  calc
    _ = 6*(60*K h^(d+d)) := by unfold B d; rw [pow_add];ring
    _ ≤ 6*(K h*K h^(d+d)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h60)
    _ = 6*K h^(d+d+1) := by rw [pow_succ']
    _ ≤ minimal h := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (K_pos h) (by unfold d;omega))
    _ ≤ cap h := min_le h

end Persist.Horizon.Range
