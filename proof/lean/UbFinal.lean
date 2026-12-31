import UbDigits
import UbRaw

/-! The absence of a cost-preserving split with first cost L implies
a strict bound for a chain. At all larger total budgets a cut can preserve
the charge exactly, including the horizontal discounts. -/
noncomputable section
namespace Persist.Horizon.Pack
open Finset
open scoped Classical
variable [sc : Scale]
set_option maxHeartbeats 1800000
variable {σ : Type} [Fintype σ]

theorem hit_of_digits (cs : σ → Shape) (h : ∀ i, OK (cs i)) (v : σ → ℕ)
    (hu : twelve (coins cs) (digits cs v)) : hit cs v := by
  obtain ⟨a,ha,he⟩ := hu
  obtain ⟨b,hb⟩ := exists_add_of_le ha
  obtain ⟨hx,hy,_,hz⟩ := merge_parts cs h v a b hb.symm
  exact ⟨merge cs a,merge cs b,hx,hy.trans he,hz⟩

theorem bound (cs : σ → Shape) (h : ∀ i, OK (cs i)) (v : σ → ℕ)
    (hc : ∀ i,chain (cs i).a ∧ chain (block (cs i)))
    (hn : ¬hit cs v) : pay cs v < L := by
  rw [←digits_pay cs h]
  refine raw_bound _ ?_ _ (mt (hit_of_digits cs h v) hn)
  rintro (i|i)
  · exact (hc i).2
  exact (hc i).1

theorem cut (cs : σ → Shape) (h : ∀ i, OK (cs i)) (v : σ → ℕ) (n : ℕ)
    (hn : 1 ≤ n) (hc : pay cs v ≤ L*(n+1)) :
    ∃ u w, u+w=v ∧ pay cs u ≤ L ∧ pay cs w ≤ L*n ∧ pay cs u + pay cs w=pay cs v := by
  rw [←digits_pay cs h] at hc
  obtain ⟨a,b,he,ha,hb⟩ := raw_cut (coins cs) (coins_ok cs h) (digits cs v) n hn hc
  obtain ⟨hx,hy,hz,hw⟩ := merge_parts cs h v a b he
  exact ⟨merge cs a,merge cs b,hx,hy.trans_le ha,hz.trans_le hb,hw⟩

end Persist.Horizon.Pack
