import UbCoins

/-! For the physical lattice points, twos and threes can occur together.
In that case two spare units of total mass suffice for exact selection. -/
noncomputable section
namespace Persist.Horizon.Pack
open Finset
open scoped Classical
variable {σ : Type} [Fintype σ]

private lemma take_even (w x : σ → ℕ)
    (h : ∀ i, 0 < x i → 0 < w i ∧ w i ≤ 2)
    (t : ℕ) (he : 2 ∣ t) (hc : t ≤ Joint.pay w x) :
    ∃ y ≤ x, Joint.pay w y = t := by
  apply select_chain w x (fun i hi => (h i hi).1) _ t _ hc
  · intro i j hi hj
    have ha := h i hi
    have hb := h j hj
    by_cases h1 : w i = 1
    · exact Or.inl (h1 ▸ one_dvd _)
    by_cases h2 : w j = 1
    · exact Or.inr (h2 ▸ one_dvd _)
    exact Or.inl (show w i = w j by omega).dvd
  · intro i hi
    have hi' := h i hi
    by_cases h1 : w i = 1
    · rw [h1]
      exact one_dvd _
    rwa [show w i = 2 by omega]

/-- Start with a three. Another three completes six. With no second three,
a one leaves an even target of two. With no one either, the remaining
twos alone can supply six. -/
lemma take_six (w x : σ → ℕ)
    (h : ∀ i, 0 < x i → 0 < w i ∧ w i ≤ 3)
    (k : σ) (hk : 0 < x k) (hw : w k = 3)
    (hc : 8 ≤ Joint.pay w x) : ∃ y ≤ x, Joint.pay w y = 6 := by
  obtain ⟨v,hv⟩ := exists_add_of_le (single_le hk)
  have hvx : v ≤ x := hv ▸ le_add_self
  rw [hv,pay_add,pay_one,hw] at hc
  by_cases h3 : ∃ i, 0 < v i ∧ w i = 3
  · obtain ⟨i,hi,hi3⟩ := h3
    refine ⟨Pi.single k 1 + Pi.single i 1,?_,?_⟩
    · rw [hv]
      exact add_le_add le_rfl (single_le hi)
    rw [pay_add,pay_one,pay_one,hw,hi3]
  push Not at h3
  have h2 : ∀ i, 0 < v i → 0 < w i ∧ w i ≤ 2 := by
    intro i hi
    have hi' := h i (hi.trans_le (hvx i))
    have hn := h3 i hi
    omega
  by_cases h1 : ∃ i, 0 < v i ∧ w i = 1
  · obtain ⟨i,hi,hi1⟩ := h1
    obtain ⟨z,hz⟩ := exists_add_of_le (single_le hi)
    have hzv : z ≤ v := hz ▸ le_add_self
    rw [hz,pay_add,pay_one,hi1] at hc
    obtain ⟨u,hu,hp⟩ := take_even w z (fun j hj => h2 j (hj.trans_le (hzv j)))
      2 (dvd_refl _) (by omega)
    refine ⟨Pi.single k 1 + (Pi.single i 1 + u),?_,?_⟩
    · rw [hv,hz]
      exact add_le_add le_rfl (add_le_add le_rfl hu)
    rw [pay_add,pay_add,pay_one,pay_one,hw,hi1,hp]
  push Not at h1
  have heven : Joint.pay w v = 2 * ∑ i, v i := by
    rw [Joint.pay,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : 0 < v i
    · have hh := h2 i hi
      have ne := h1 i hi
      rw [show w i = 2 by omega]
    rw [show v i = 0 by omega,mul_zero,mul_zero]
  obtain ⟨u,hu,he⟩ := take_even w v h2 6 (by decide) (by omega)
  exact ⟨u,hu.trans hvx,he⟩

variable [cap : Scale]

private lemma large_denom {a b : ℕ} (ha : denom a) (hb : denom b)
    (h : a ≤ b) (hbig : 3 < b) : a ∣ b := by
  have hb' : chain b := hb.2.2.resolve_right (by omega)
  have hs := (cap.admissible b hb').2.2
  have h6 : 6 ∣ b := hs.resolve_left (by omega) |>.resolve_left (by omega) |>.resolve_left (by omega)
  rcases ha.2.2 with hr|rfl|rfl
  · rcases cap.ordered _ _ hr hb' with hd|hd
    · exact hd
    exact (le_antisymm h (Nat.le_of_dvd ha.1 hd)).dvd
  · exact dvd_trans (by decide : 2 ∣ 6) h6
  exact dvd_trans (by decide : 3 ∣ 6) h6

theorem physical (w : σ → ℕ) (h : ∀ i, denom (w i)) (x : σ → ℕ)
    (hc : L + 2 ≤ Joint.pay w x) : twelve w x := by
  refine select_steps w x 2 ?_ L (fun i _ => (h i).2.1) hc
  intro v _ t ht hd hsum
  obtain ⟨k,hk,hmax⟩ := available w v (by omega)
  by_cases hm : ∀ i, 0 < v i → w i ∣ w k
  · refine ⟨Pi.single k 1,single_le hk,?_⟩
    rw [pay_one]
    exact ⟨(h k).1,Nat.le_of_dvd ht (hd k hk),hm⟩
  push Not at hm
  obtain ⟨i,hi,hbad⟩ := hm
  have hle := hmax i hi
  have hwk : w k ≤ 3 := le_of_not_gt fun ht' => hbad (large_denom (h i) (h k) hle ht')
  have hne : w i ≠ w k := fun e => hbad e.dvd
  have h1 : w i ≠ 1 := by
    intro e
    exact hbad (by rw [e]; exact one_dvd _)
  have hpos := (h i).1
  have hi2 : w i = 2 := by omega
  have hk3 : w k = 3 := by omega
  have ht2 := hd i hi
  have ht3 := hd k hk
  rw [hi2] at ht2
  rw [hk3] at ht3
  have ht6 : 6 ≤ t := by omega
  have hsmall : ∀ j, 0 < v j → 0 < w j ∧ w j ≤ 3 :=
    fun j hj => ⟨(h j).1,(hmax j hj).trans hwk⟩
  obtain ⟨u,hu,he⟩ := take_six w v hsmall k hk hk3 (by omega)
  refine ⟨u,hu,?_⟩
  rw [he]
  refine ⟨by decide,ht6,?_⟩
  intro j hj
  have hs := hsmall j hj
  rcases show w j = 1 ∨ w j = 2 ∨ w j = 3 by omega with e|e|e <;> rw [e] <;> decide

end Persist.Horizon.Pack
