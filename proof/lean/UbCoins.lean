import UaData

/-! Selection at an arbitrary target divisible by every occupied weight.
A step chooses positive mass that all remaining weights divide. This gives
exact selection on divisibility chains, even if some indices are unused. -/
noncomputable section
namespace Persist.Horizon.Pack
open Finset
open scoped Classical
variable {σ : Type} [Fintype σ]

lemma pay_add (w x y : σ → ℕ) : Joint.pay w (x+y) = Joint.pay w x + Joint.pay w y := by
  simp [Joint.pay,mul_add,sum_add_distrib]

lemma pay_one (w : σ → ℕ) (i : σ) : Joint.pay w (Pi.single i 1) = w i := by
  simp [Joint.pay,Pi.single_apply]

omit [Fintype σ] in
lemma single_le {x : σ → ℕ} {i : σ} (hi : 0 < x i) : Pi.single i 1 ≤ x := by
  intro j
  by_cases e : j=i
  · subst j
    simpa using hi
  rw [Pi.single_eq_of_ne e]
  exact Nat.zero_le _

lemma available (w x : σ → ℕ) (hp : 0 < Joint.pay w x) :
    ∃ i, 0 < x i ∧ ∀ j, 0 < x j → w j ≤ w i := by
  let s := univ.filter (fun i => 0 < x i)
  have hs : s.Nonempty := by
    by_contra h
    have hx : x = 0 := by
      funext i
      by_contra he
      exact h ⟨i,mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero he⟩⟩
    simp [hx,Joint.pay] at hp
  obtain ⟨i,hi,hm⟩ := s.exists_max_image w hs
  exact ⟨i,(mem_filter.mp hi).2,fun j hj => hm j (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩

/-- The extra allowance is preserved as the target decreases. -/
lemma select_steps (w X : σ → ℕ) (extra : ℕ)
    (step : ∀ x ≤ X, ∀ t : ℕ, 0 < t → (∀ i, 0 < x i → w i ∣ t) →
       t + extra ≤ Joint.pay w x →
       ∃ u ≤ x, 0 < Joint.pay w u ∧ Joint.pay w u ≤ t ∧
         ∀ i, 0 < x i → w i ∣ Joint.pay w u)
    (t : ℕ) (hd : ∀ i, 0 < X i → w i ∣ t)
    (hc : t + extra ≤ Joint.pay w X) : ∃ u ≤ X, Joint.pay w u = t := by
  suffices hh : ∀ x ≤ X, (∀ i, 0 < x i → w i ∣ t) →
      t + extra ≤ Joint.pay w x → ∃ u ≤ x, Joint.pay w u = t from
    hh X le_rfl hd hc
  clear hd hc
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro x hx ht hc
    by_cases h0 : t = 0
    · exact ⟨0,fun _ => Nat.zero_le _,by simp [Joint.pay,h0]⟩
    obtain ⟨u,hu,hpos,hle,hdvd⟩ := step x hx t (Nat.pos_of_ne_zero h0) ht hc
    obtain ⟨v,hv⟩ := exists_add_of_le hu
    have hvx : v ≤ x := hv ▸ le_add_self
    have hres : ∀ i, 0 < v i → w i ∣ t - Joint.pay w u := by
      intro i hi
      have hp := hi.trans_le (hvx i)
      exact Nat.dvd_sub (ht i hp) (hdvd i hp)
    rw [hv,pay_add] at hc
    obtain ⟨y,hy,he⟩ := ih (t-Joint.pay w u) (by omega) v (hvx.trans hx) hres (by omega)
    exact ⟨u+y,by rw [hv]; exact add_le_add le_rfl hy,by rw [pay_add,he]; omega⟩

lemma select_chain (w x : σ → ℕ)
    (hp : ∀ i, 0 < x i → 0 < w i)
    (ho : ∀ i j, 0 < x i → 0 < x j → w i ∣ w j ∨ w j ∣ w i)
    (t : ℕ) (hd : ∀ i, 0 < x i → w i ∣ t) (hc : t ≤ Joint.pay w x) :
    ∃ y ≤ x, Joint.pay w y = t := by
  refine select_steps w x 0 ?_ t hd hc
  intro y hy k hk hdiv hpay
  obtain ⟨i,hi,hmax⟩ := available w y (by omega)
  refine ⟨Pi.single i 1,single_le hi,?_⟩
  rw [pay_one]
  refine ⟨hp i (hi.trans_le (hy i)),Nat.le_of_dvd hk (hdiv i hi),?_⟩
  intro j hj
  rcases ho j i (hj.trans_le (hy j)) (hi.trans_le (hy i)) with h | h
  · exact h
  have hle := Nat.le_of_dvd (hp j (hj.trans_le (hy j))) h
  exact (le_antisymm (hmax j hj) hle).dvd

variable [cap : Scale]

def twelve (w x : σ → ℕ) : Prop := ∃ y ≤ x, Joint.pay w y = L

theorem raw_bound (w : σ → ℕ) (h : ∀ i, chain (w i)) (x : σ → ℕ)
    (hn : ¬twelve w x) : Joint.pay w x < L := by
  by_contra! hc
  exact hn (select_chain w x (fun i _ => (of_chain (h i)).1)
    (fun i j _ _ => cap.ordered _ _ (h i) (h j)) L
    (fun i _ => (of_chain (h i)).2.1) hc)

end Persist.Horizon.Pack
