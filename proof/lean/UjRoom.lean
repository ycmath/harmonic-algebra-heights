import UjScale

/-! A common number of low bundles works for every number of high
unit choices. The remaining budget absorbs the change in high cost. -/
namespace Persist.Horizon.Range
variable [zoom : Stretch]
set_option maxHeartbeats 2200000

def bundles (h k : ℕ) := cap h / (2*B h k) - 1

structure Room (a b p q l k n : ℕ) : Prop where
  a_pos : 0 < a
  b_pos : 0 < b
  small : (6*k+8)*a ≤ b
  many : 4*b ≤ n
  per : a*p = 2*b
  cap_eq : 2*b*(n+1) = l
  height : p*(n+1) = q

theorem cap_div (h k : ℕ) : 2*B h k*(bundles h k+1) = cap h := by
  have hpos := Nat.div_pos (B_lt_cap h k).le (by have := B_pos h k;omega)
  rw [bundles,Nat.sub_add_cancel hpos,Nat.mul_div_cancel' (two_B_cap h k)]

theorem many_bundles (h k : ℕ) : 4*B h k ≤ bundles h k := by
  have hb := B_pos h k
  have he : 5*B h k ≤ bundles h k+1 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*B h k by omega)
    rw [cap_div]
    exact (show 2*B h k*(5*B h k)=10*B h k*B h k by ring).le.trans (cap_wide h k)
  omega

theorem room (h k : ℕ) (hk : k ≤ h) :
    Room (A h k) (B h k) (2*B h k/A h k) (cap h/A h k) (cap h) k (bundles h k) := by
  have ha := A_pos h k
  have hp : A h k * (2*B h k/A h k) = 2*B h k :=
    Nat.mul_div_cancel' (dvd_trans (A_dvd_B h k hk) (dvd_mul_left _ _))
  refine ⟨ha,B_pos h k,A_safe h k hk,many_bundles h k,hp,cap_div h k,?_⟩
  apply Nat.eq_of_mul_eq_mul_left ha
  rw [←mul_assoc,hp,cap_div,Nat.mul_div_cancel' (A_dvd_cap h k hk)]

theorem band_low (h k j : ℕ) (hk : k ≤ h) (hj : band h k j) :
    (k+4)*(cap h/A h k) ≤ j := by
  have hc := Nat.mul_div_cancel' (A_dvd_cap h k hk)
  unfold band at hj
  split at hj
  · next h0 =>
    refine le_trans ?_ hj.1
    apply (Nat.le_div_iff_mul_le (by decide : 0<6)).mpr
    calc
      _ = (6*(k+4))*(cap h/A h k) := by ring
      _ ≤ A h k*(cap h/A h k) := Nat.mul_le_mul_right _ (by
        have := A_big h k
        omega)
      _ = cap h := hc
  next h0 =>
    refine le_trans ?_ hj.1
    apply (Nat.le_div_iff_mul_le (show 0 < 3*A h (k-1) by have := A_pos h (k-1);omega)).mpr
    have hw : 3*(k+4) ≤ K h := by unfold K;omega
    calc
      _ = (A h (k-1)*(3*(k+4)))*(cap h/A h k) := by ring
      _ ≤ (A h (k-1)*K h)*(cap h/A h k) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw)
      _ = cap h := by rw [←A_prev h k (by omega),hc]

theorem band_high (h k j : ℕ) (hk : k ≤ h) (hj : band h k j) :
    j ≤ (k+1)*cap h + (bundles h k + 1) := by
  unfold band at hj
  split at hj
  · next hk0 => subst k;simp only [zero_add,one_mul];omega
  next hk0 =>
    refine hj.2.trans (Nat.add_le_add_left (Nat.div_le_of_le_mul ?_) _)
    have hw : (k+1)*2 ≤ K h := by unfold K;omega
    calc
      (k+1)*cap h = ((k+1)*2)*B h k*(bundles h k+1) := by
        conv => lhs; rw [←cap_div h k]
        ring
      _ ≤ K h * B h k * (bundles h k+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hw)
      _ = B h (k-1)*(bundles h k+1) := by rw [B_prev h k (by omega) hk,mul_comm (K h)]

end Persist.Horizon.Range
