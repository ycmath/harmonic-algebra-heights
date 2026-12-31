import UvBuild

/-! A high switch uses the same budget on each side. The compensator
has weight ρ times the chosen activation. -/
noncomputable section
namespace Persist.Horizon.Book.Assembly
set_option maxHeartbeats 2200000

lemma budget_high (d ρ : ℕ) (A : List ℕ) :
    budget (A.map (high d ρ)) = 2*ρ*A.sum := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [List.map_cons,budget_cons,ih,List.sum_cons]
    simp only [chargeSwitch,high,price_append,price_repeat,price_cons,price_nil]
    ring

variable [sc : Scale] {M B a u ρ : ℕ}

lemma high_clean (ha : chain a) (hra : chain (ρ*a)) (hl : chain L)
    (ham : a ≤ M) (hram : ρ*a ≤ M) (hbl : B ≤ L) :
    Clean M B (high L ρ a) := by
  have hd := (sc.admissible a ha).2.1
  have hr := (sc.admissible _ hra).2.1
  refine ⟨good_app.mpr ⟨?_,?_⟩,good_app.mpr ⟨?_,?_⟩,?_⟩
  · exact repeat_ready _ (ready_attach _ _ ha hl hd ham hbl)
  · exact single_ready (ready_pure _ hra hram)
  · exact repeat_ready _ (ready_pure _ ha ham)
  · exact single_ready (ready_attach _ _ hra hl hr hram hbl)
  simp [high]

lemma highs (hu : chain u) (hr : chain ρ) (hru : chain (ρ*u)) (hl : chain L)
    (hur : ρ ≤ 3) (hbl : B ≤ L) (k t : ℕ) (ht : t ≤ k) :
    ∃ a : List ℕ, a.length=k ∧ (∀ i ∈ a, 0 < i) ∧
      a.sum=t+(k-t)*u ∧ (a.map (highExp L)).sum=t*(L+1)+(k-t)*(L/u+1) ∧
      Safe (3*u) B (a.map (high L ρ)) ∧ budget (a.map (high L ρ)) ≤ 6*k*u := by
  let a := List.replicate t 1 ++ List.replicate (k-t) u
  have hp := (sc.admissible u hu).1
  have hm (i : ℕ) (hi : i∈a) : i=1 ∨ i=u := by
    rcases List.mem_append.mp hi with h|h
    · exact Or.inl (List.mem_replicate.mp h).2
    exact Or.inr (List.mem_replicate.mp h).2
  have hs : a.sum=t+(k-t)*u := by simp [a]
  refine ⟨a,?_,?_,hs,?_,?_,?_⟩
  · simp [a,Nat.add_sub_of_le ht]
  · intro i hi
    rcases hm i hi with rfl|rfl <;> omega
  · simp [a,highExp]
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    rcases hm i hi with rfl|rfl
    · exact high_clean one_chain (by simpa using hr) hl (by omega) (by omega) hbl
    exact high_clean hu hru hl (by omega) (Nat.mul_le_mul_right _ hur) hbl
  rw [budget_high,hs]
  calc
    _ ≤ 6*(t+(k-t)*u) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 6*(t*u+(k-t)*u) := Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hp) _)
    _ = 6*k*u := by rw [←add_mul,Nat.add_sub_of_le ht,mul_assoc]

end Persist.Horizon.Book.Assembly
