import UjGrowth

/-! The regular denominations in a single realization are on one
divisibility chain. The two values of ρ describe separate realizations. -/
namespace Persist.Horizon.Range
variable [zoom : Stretch]
set_option maxHeartbeats 2000000

def coins (h k ρ : ℕ) : List ℕ :=
  [1,ρ,6,A h k,ρ*A h k,B h k,2*B h k,cap h]

omit zoom in
private lemma continue_chain {a b : ℕ} {l : List ℕ} (hab : a ∣ b)
    (hl : (b::l).Pairwise (· ∣ ·)) : (a::b::l).Pairwise (· ∣ ·) := by
  refine List.pairwise_cons.mpr ⟨?_,hl⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact hab
  exact dvd_trans hab ((List.pairwise_cons.mp hl).1 x hx)

theorem coin_order (h k ρ : ℕ) (hk : k ≤ h) (hr : ρ=2 ∨ ρ=3) :
    (coins h k ρ).Pairwise (· ∣ ·) := by
  apply continue_chain (one_dvd ρ)
  apply continue_chain (rho_six hr)
  apply continue_chain (six_A h k)
  apply continue_chain (dvd_mul_left (A h k) ρ)
  apply continue_chain (rho_A_B h k ρ hk hr)
  apply continue_chain (dvd_mul_left (B h k) 2)
  apply continue_chain (two_B_cap h k)
  simp

theorem coin_legal (h k ρ : ℕ) (hk : k ≤ h) (hr : ρ=2 ∨ ρ=3)
    (i : ℕ) (hi : i ∈ coins h k ρ) :
    0 < i ∧ i ∣ cap h ∧ (i=1 ∨ i=2 ∨ i=3 ∨ 6 ∣ i) := by
  have hcap := cap_pos h
  have hb := B_dvd_cap h k
  have h3 : ρ ∣ cap h := dvd_trans (rho_six hr) (six_cap h)
  have h4 : ρ*A h k ∣ cap h := dvd_trans (rho_A_B h k ρ hk hr) hb
  have ha : 6 ∣ ρ*A h k := dvd_trans (six_A h k) (dvd_mul_left _ _)
  have h6 : 6 ∣ 2*B h k := dvd_trans (six_B h k) (dvd_mul_left _ _)
  simp only [coins,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide,one_dvd _,Or.inl rfl⟩
  · exact ⟨by omega,h3,Or.inr (by omega)⟩
  · exact ⟨by decide,six_cap h,by simp⟩
  · exact ⟨A_pos h k,A_dvd_cap h k hk,by simp [six_A]⟩
  · exact ⟨Nat.pos_of_dvd_of_pos h4 hcap,h4,by simp [ha]⟩
  · exact ⟨B_pos h k,hb,by simp [six_B]⟩
  · exact ⟨Nat.pos_of_dvd_of_pos (two_B_cap h k) hcap,two_B_cap h k,by simp [h6]⟩
  exact ⟨hcap,dvd_refl _,by simp [six_cap]⟩

def mkScale (h k ρ : ℕ) (hk : k ≤ h) (hr : ρ=2 ∨ ρ=3) : Scale where
  level := cap h
  big := cap_big h
  six := six_cap h
  regular i := i ∈ coins h k ρ
  unit := by simp [coins]
  sixth := by simp [coins]
  admissible := coin_legal h k ρ hk hr
  ordered := by
    intro i j hi hj
    by_cases he : i=j
    · exact Or.inl (he ▸ dvd_refl _)
    have hs : Symmetric (fun x y : ℕ => x ∣ y ∨ y ∣ x) := fun _ _ x => x.symm
    have ho : (coins h k ρ).Pairwise (fun x y => x ∣ y ∨ y ∣ x) :=
      (coin_order h k ρ hk hr).imp (fun h => Or.inl h)
    exact ho.forall hs hi hj he

end Persist.Horizon.Range
