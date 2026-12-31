import YbDigits

/-! The absence of a cost-preserving split with first cost 12 implies
the universal bound 17. At all larger total budgets a cut can preserve
the charge exactly, including the horizontal discounts. -/
noncomputable section
namespace Persist.Twelve.Pack
open Finset
open scoped Classical
set_option maxHeartbeats 1800000
variable {σ : Type} [Fintype σ]

theorem hit_of_digits (cs : σ → Shape) (h : ∀ i, OK (cs i)) (v : σ → ℕ)
    (hu : twelve (coins cs) (digits cs v)) : hit cs v := by
  obtain ⟨a,ha,he⟩ := hu
  obtain ⟨b,hb⟩ := exists_add_of_le ha
  obtain ⟨hx,hy,_,hz⟩ := merge_parts cs h v a b hb.symm
  exact ⟨merge cs a,merge cs b,hx,hy.trans he,hz⟩

theorem bound (cs : σ → Shape) (h : ∀ i, OK (cs i)) (v : σ → ℕ)
    (hn : ¬hit cs v) : pay cs v ≤ 17 := by
  rw [←digits_pay cs h]
  exact raw_bound _ (coins_ok cs h) _ (mt (hit_of_digits cs h v) hn)

theorem cut (cs : σ → Shape) (h : ∀ i, OK (cs i)) (v : σ → ℕ) (n : ℕ)
    (hn : 1 ≤ n) (hc : pay cs v ≤ 12*(n+1)) :
    ∃ u w, u+w=v ∧ pay cs u ≤ 12 ∧ pay cs w ≤ 12*n ∧ pay cs u + pay cs w=pay cs v := by
  rw [←digits_pay cs h] at hc
  obtain ⟨a,b,he,ha,hb⟩ := raw_cut (coins cs) (coins_ok cs h) (digits cs v) n hn hc
  obtain ⟨hx,hy,hz,hw⟩ := merge_parts cs h v a b he
  exact ⟨merge cs a,merge cs b,hx,hy.trans_le ha,hz.trans_le hb,hw⟩

end Persist.Twelve.Pack
