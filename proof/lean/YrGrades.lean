import YrFold

/-! Read one vector's contribution to the two exponent-graded sums.
At the first height the unused capacity chooses the first exponent.
In later heights only the excess of charge over degree matters. -/
noncomputable section
namespace Persist.Twelve.Read
open Finset
open scoped Classical
set_option maxHeartbeats 2200000

variable {σ : Type} [Fintype σ]

lemma fits_cloud (E : List σ) (h₂ : ∀ i, i ∈ E) (v : σ → ℕ)
    (h : size v ≤ 17) : v ∈ cloud E := by
  rw [mem_cloud]
  intro i
  have h' : v i ≤ size v := single_le_sum (f:=v) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact ⟨fun _ => h'.trans h,fun hi => (hi (h₂ i)).elim⟩

lemma take_ge (s : Bool) (j : ℕ) : j ≤ Twelve.take s j := by
  unfold Twelve.take UnitGap.wob
  split_ifs <;> omega

lemma lead_grades (c : σ → Shape) (h : ∀ i,OK (c i)) (s : Bool) (v : σ → ℕ) :
    lead c s 12 v = ∑ j ∈ range 13, if size v ≤ j ∧
      Twelve.take s (j-size v)+pay c v ≤ 12 then radix^j else 0 := by
  have hs := size_le_pay c h v
  by_cases hv : pay c v ≤ 12
  · rw [lead,if_pos hv,front,sumTo_eq,←sum_filter,←sum_filter,mul_sum]
    refine sum_bij (fun i _ => size v+i) ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨ha,hb⟩ := mem_filter.mp hi
      rw [mem_range] at ha
      rw [mem_filter,mem_range,Nat.add_sub_cancel_left]
      dsimp only
      exact ⟨by omega,by omega,by omega⟩
    · intro i _ j _ he
      exact Nat.add_left_cancel he
    · intro j hj
      obtain ⟨_,ha,hb⟩ := mem_filter.mp hj
      have := take_ge s (j-size v)
      refine ⟨j-size v,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,?_⟩
      exact Nat.add_sub_of_le ha
    intro i _
    exact (pow_add _ _ _).symm
  rw [lead,if_neg hv]
  symm
  exact sum_eq_zero (fun j _ => if_neg (by omega))

lemma rest_grades (c : σ → Shape) (h : ∀ i,OK (c i)) (v : σ → ℕ) :
    rest c 17 1 v = ∑ d ∈ range 18,
      if ¬hit c v ∧ pay c v = d+size v then radix^d else 0 := by
  rw [rest,init_bad]
  by_cases hv : hit c v
  · simp [hv]
  have ha := Pack.bound _ h v hv
  have hb := size_le_pay c h v
  rw [if_pos ⟨ha,hv⟩,sum_eq_single_of_mem (pay c v-size v) (mem_range.mpr (by omega)),
      if_pos ⟨hv,by omega⟩]
  intro i _ hi
  exact if_neg (by omega)

lemma weighted_count {α : Type} (S : Finset α) (P : α → Prop) [DecidablePred P]
    (h : ∀ x, P x → x ∈ S) (n : ℕ) :
    (∑ x ∈ S, if P x then n else 0) = Nat.card {x // P x} * n := by
  have e : Nat.card {x // P x} = #(S.filter P) := by
    rw [←Fintype.card_coe,←Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.subtypeEquivRight (fun x => ?_))
    change P x ↔ x ∈ S.filter P
    rw [mem_filter]
    exact ⟨fun hx => ⟨h x hx,hx⟩,And.right⟩
  rw [←sum_filter,sum_const,smul_eq_mul,e]

end Persist.Twelve.Read
