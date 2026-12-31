import AttachVar

noncomputable section
namespace Persist.Horizon.Audit.Cone
open GeoJoin Harmonic MvPolynomial
open scoped Classical
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000

open Finset
variable {ι : Type} [Fintype ι]

def lengthD (e : ι → ℕ) : ℕ := ∏ i,e i
def tick (e : ι → ℕ) (i : ι) := lengthD e / e i
def weight (e : ι → ℕ) (α : ι →₀ ℕ) := ∑ i, tick e i * α i

variable {e : ι → ℕ}

lemma goodD (he : ∀ i,0 < e i) : 0 < lengthD e :=
  prod_pos (fun i _ => he i)

lemma tick_mul (e : ι → ℕ) (i : ι) : tick e i * e i = lengthD e :=
  Nat.div_mul_cancel (dvd_prod_of_mem e (mem_univ i))

lemma weight_eq (he : ∀ i,0 < e i) (α : ι →₀ ℕ) :
    (weight e α : ℚ) = energy e α * lengthD e := by
  simp only [weight,Nat.cast_sum,Nat.cast_mul,energy,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have z : (e i : ℚ) ≠ 0 := by exact_mod_cast (he i).ne'
  have h : (tick e i : ℚ)*e i = lengthD e := by exact_mod_cast tick_mul e i
  rw [div_mul_eq_mul_div,eq_div_iff z]
  linear_combination (α i : ℚ)*h

lemma cost_bound {J : Finset ι} {n : ℕ} {f : MvPolynomial ι ℝ} (he : ∀ i,0 < e i)
    (hf : Fits e J n f) {α : ι →₀ ℕ} (ha : α ∈ f.support) :
    weight e α ≤ n*lengthD e ∧
      (weight e α = n*lengthD e → ∀ i ∈ J, α i = 0) := by
  have h := hf α (mem_support_iff.mp ha)
  have hz : 0 < (lengthD e : ℚ) := by exact_mod_cast goodD he
  constructor
  · have hk := (weight_eq he α).trans_le (mul_le_mul_of_nonneg_right h.1 hz.le)
    exact_mod_cast hk
  intro hw
  apply h.2
  apply mul_right_cancel₀ hz.ne'
  rw [←weight_eq he,hw,Nat.cast_mul]
end Persist.Horizon.Audit.Cone
