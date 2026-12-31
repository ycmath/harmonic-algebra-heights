import UaHit
import UbBill
import UbCoins

/-! Expand each exponent into the quotient and the remainder.
A subvector cannot carry in any remainder position, so recombination
preserves both the exponent vector and the exact total payment. -/
noncomputable section
namespace Persist.Horizon.Pack
open Finset
open scoped Classical
variable [sc : Scale]
set_option maxHeartbeats 2200000

variable {σ : Type}

def coins (cs : σ → Shape) : σ ⊕ σ → ℕ :=
  Sum.elim (fun i => block (cs i)) (fun i => (cs i).a)

def digits (cs : σ → Shape) (v : σ → ℕ) : σ ⊕ σ → ℕ :=
  Sum.elim (fun i => v i / (cs i).q) (fun i => v i % (cs i).q)

def merge (cs : σ → Shape) (x : σ ⊕ σ → ℕ) : σ → ℕ :=
  fun i => (cs i).q * x (.inl i) + x (.inr i)

lemma coins_ok (cs : σ → Shape) (h : ∀ i, OK (cs i)) : ∀ j, denom (coins cs j) := by
  rintro (i|i)
  · exact (h i).2.2.2.1
  exact (h i).1

omit sc in
lemma merge_sum (cs : σ → Shape) (x y : σ ⊕ σ → ℕ) :
    merge cs x + merge cs y = merge cs (x+y) := by
  funext i
  simp only [Pi.add_apply,merge,Nat.mul_add]
  omega

omit sc in
lemma merge_digits (cs : σ → Shape) (v : σ → ℕ) : merge cs (digits cs v)=v :=
  funext fun i => Nat.div_add_mod (v i) (cs i).q

variable [Fintype σ]

theorem digits_pay (cs : σ → Shape) (h : ∀ i, OK (cs i)) (v : σ → ℕ) :
    Joint.pay (coins cs) (digits cs v) = pay cs v := by
  rw [Joint.pay,Fintype.sum_sum_type,←sum_add_distrib,pay]
  exact sum_congr rfl fun i _ => (normal (cs i) (h i) (v i)).symm

theorem part_pay (cs : σ → Shape) (h : ∀ i, OK (cs i)) (v : σ → ℕ)
    (x : σ ⊕ σ → ℕ) (hx : x ≤ digits cs v) :
    pay cs (merge cs x) = Joint.pay (coins cs) x := by
  rw [Joint.pay,Fintype.sum_sum_type,←sum_add_distrib,pay]
  refine sum_congr rfl fun i _ => ?_
  have hr : x (.inr i) < (cs i).q :=
    (hx (.inr i)).trans_lt (Nat.mod_lt (v i) (h i).2.1)
  exact block_split (cs i) (h i) (x (.inl i)) (x (.inr i)) hr

theorem merge_parts (cs : σ → Shape) (h : ∀ i, OK (cs i)) (v : σ → ℕ)
    (x y : σ ⊕ σ → ℕ) (he : x+y = digits cs v) :
    merge cs x + merge cs y = v ∧
    pay cs (merge cs x) = Joint.pay (coins cs) x ∧
    pay cs (merge cs y) = Joint.pay (coins cs) y ∧
    pay cs (merge cs x)+pay cs (merge cs y)=pay cs v := by
  have hx : x ≤ digits cs v := he ▸ le_self_add (a:=x) (b:=y)
  have hy : y ≤ digits cs v := he ▸ le_add_self (a:=y) (b:=x)
  have ha := part_pay cs h v x hx
  have hb := part_pay cs h v y hy
  refine ⟨by rw [merge_sum,he,merge_digits],ha,hb,?_⟩
  rw [ha,hb,←pay_add,he,digits_pay cs h]

end Persist.Horizon.Pack
