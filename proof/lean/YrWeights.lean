import YrForbidden

noncomputable section
namespace Persist.Twelve.Read
open Finset
open scoped Classical
set_option maxHeartbeats 2000000

variable {σ : Type} [Fintype σ] {i : σ} {v : σ → ℕ}

def lead (c : σ → Shape) (s : Bool) (m : ℕ) (v : σ → ℕ) :=
  if pay c v ≤ m then radix^size v * front s [] (m-pay c v) else 0

def rest (c : σ → Shape) (m b : ℕ) (v : σ → ℕ) :=
  if pay c v ≤ m ∧ ¬bad c v b then radix^(pay c v-size v) else 0

lemma lead_step (c : σ → Shape) (s : Bool) (m a : ℕ) (hv : v i=0) :
    lead c s m (setAt v i a) =
      if bill (c i) a ≤ m then radix^a*lead c s (m-bill (c i) a) v else 0 := by
  rw [lead,pay_set c _ hv,size_set _ hv,lead,pow_add,mul_assoc,Nat.sub_sub]
  split_ifs <;> omega

lemma rest_step (c : σ → Shape) (h : ∀ i,OK (c i)) (m b a : ℕ) (hv : v i=0) :
    rest c m b (setAt v i a) =
      if bill (c i) a ≤ m then
        radix^(bill (c i) a-a)*rest c (m-bill (c i) a) (advance (c i) a b) v else 0 := by
  have h₁ := size_le_pay c h v
  have h₂ := Pack.ge _ (h i) a
  have he : bill (c i) a+pay c v-(a+size v) = bill (c i) a-a + (pay c v-size v) := by omega
  rw [rest,pay_set c _ hv,size_set _ hv,rest,move_bad c h _ _ hv,he,pow_add]
  by_cases hx : bad c v (advance (c i) a b)
  · simp [hx]
  simp only [hx,not_false_eq_true,and_true]
  split_ifs <;> omega

lemma sum_cap (f : ℕ → ℕ) (m : ℕ) (hm : m≤17)
    (hz : ∀ i, m < i → f i=0) :
    sumTo f (m+1) = ∑ i ∈ range 18, f i := by
  rw [sumTo_eq]
  refine sum_subset (range_mono (by omega)) ?_
  intro i _ h
  rw [mem_range] at h
  exact hz i (by omega)

end Persist.Twelve.Read
