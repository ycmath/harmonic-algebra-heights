import YrWeights

/-! The numeric recursors agree with finite weighted sums over every
coordinate subset in any order, uniformly in the remaining capacity. -/
noncomputable section
namespace Persist.Twelve.Read
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000

variable {σ : Type} [Fintype σ]

theorem front_sum (c : σ → Shape) (h : ∀ i,OK (c i)) (s : Bool)
    (E : List σ) (h₁ : E.Nodup) (m : ℕ) (hm : m ≤ 17) :
    front s (E.map c) m = ∑ v ∈ cloud E, lead c s m v := by
  induction E generalizing m with
  | nil =>
    rw [List.map_nil,cloud_nil,sum_singleton,lead,pay_zero,size_zero]
    simp
  | cons i E ih =>
    obtain ⟨hi,hE⟩ := List.nodup_cons.mp h₁
    rw [List.map_cons,front,sum_cap _ m hm,split_cloud E i hi]
    · refine sum_congr rfl fun a _ => ?_
      have hw (v : σ → ℕ) (hv : v ∈ cloud E) := lead_step c s m a (off hi hv)
      rw [sum_congr rfl hw]
      split
      · rw [ih hE _ (by omega),mul_sum]
      simp
    intro a ha
    have := Pack.ge _ (h i) a
    exact if_neg (by omega)

theorem later_sum (c : σ → Shape) (h : ∀ i,OK (c i))
    (E : List σ) (h₁ : E.Nodup) (m b : ℕ) (hm : m ≤ 17) :
    later (E.map c) m b = ∑ v ∈ cloud E, rest c m b v := by
  induction E generalizing m b with
  | nil =>
    rw [List.map_nil,later,cloud_nil,sum_singleton,rest,pay_zero,size_zero,zero_bad]
    split_ifs <;> simp_all
  | cons i E ih =>
    obtain ⟨hi,hE⟩ := List.nodup_cons.mp h₁
    rw [List.map_cons,later]
    split
    · next hb =>
      symm
      refine sum_eq_zero fun v _ => ?_
      rw [rest,if_neg (fun e => e.2 (previous_hit c v b hb))]
    rw [sum_cap _ m hm,split_cloud E i hi]
    · refine sum_congr rfl fun a _ => ?_
      have hw (v : σ → ℕ) (hv : v ∈ cloud E) := rest_step c h m b a (off hi hv)
      rw [sum_congr rfl hw]
      split
      · rw [ih hE _ _ (by omega),mul_sum]
      simp
    intro a ha
    have := Pack.ge _ (h i) a
    exact if_neg (by omega)

end Persist.Twelve.Read
