import YbCoins

/-! Exact 12-packets on an arbitrary finite collection. Within each
denomination, selecting a prescribed number of coins is sufficient. -/
noncomputable section
namespace Persist.Twelve.Pack
open Finset
open scoped Classical
set_option maxHeartbeats 2400000

variable {σ : Type} [Fintype σ]

def group (x : σ → ℕ) (f : σ → Fin 6) (j : Fin 6) (i : σ) :=
  if f i=j then x i else 0

def counts (x : σ → ℕ) (f : σ → Fin 6) (j : Fin 6) :=
  ∑ i, group x f j i

lemma total (w x : σ → ℕ) (f : σ → Fin 6) (hw : ∀ i, values (f i) = w i) :
    Joint.pay values (counts x f) = Joint.pay w x := by
  simp only [Joint.pay,counts,group,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  simp [hw]

theorem lift (w x : σ → ℕ) (f : σ → Fin 6) (hw : ∀ i, values (f i) = w i)
    (h : twelve values (counts x f)) : twelve w x := by
  obtain ⟨z,hz,hq⟩ := h
  choose y hy he using fun j =>
    Layers.Integral.take_bounded univ (group x f j) (z j) (hz j)
  refine ⟨∑ j, y j,?_,?_⟩
  · intro i
    rw [sum_apply]
    apply le_trans (sum_le_sum (fun j _ => hy j i))
    simp [group]
  rw [Joint.pay]
  simp only [sum_apply,mul_sum]
  rw [sum_comm,←hq,Joint.pay]
  refine sum_congr rfl fun j _ => ?_
  rw [←he j,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases e : f i=j
  · rw [←e,hw]
  have h0 := hy j i
  rw [group,if_neg e] at h0
  rw [Nat.eq_zero_of_le_zero h0,mul_zero,mul_zero]

theorem raw_bound (w : σ → ℕ) (h : ∀ i, denom (w i)) (x : σ → ℕ)
    (hn : ¬twelve w x) : Joint.pay w x ≤ 17 := by
  choose f hf using fun i => listed (h i)
  by_contra! ht
  have hg : 18 ≤ Joint.pay values (counts x f) := by rw [total w _ _ hf];omega
  exact hn (lift w x f hf (six _ hg))

lemma pay_add (w x y : σ → ℕ) : Joint.pay w (x+y) = Joint.pay w x + Joint.pay w y := by
  simp [Joint.pay,mul_add,sum_add_distrib]

lemma pay_one (w : σ → ℕ) (i : σ) : Joint.pay w (Pi.single i 1) = w i := by
  simp [Joint.pay,Pi.single_apply]

lemma greedy (w : σ → ℕ) (h : ∀ i,denom (w i)) (x : σ → ℕ)
    (hn : ¬twelve w x) (n : ℕ) (hx : n ≤ Joint.pay w x) :
    ∃ u, u ≤ x ∧ n ≤ Joint.pay w u ∧ Joint.pay w u ≤ n+5 := by
  generalize he : Joint.pay w x = r at hx
  induction r using Nat.strong_induction_on generalizing x with
  | h r ih =>
    by_cases hr : r ≤ n+5
    · exact ⟨x,le_rfl,by omega,by omega⟩
    obtain ⟨i,hi⟩ : ∃ i, 1 ≤ x i := by
      by_contra! h0
      have hx0 : x=0 := funext fun i => Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (h0 i))
      rw [hx0,show Joint.pay w 0 = 0 by simp [Joint.pay]] at he
      omega
    have hu : Pi.single i 1 ≤ x := by
      intro j
      by_cases e : j=i
      · subst j;simpa using hi
      rw [Pi.single_eq_of_ne e]
      exact Nat.zero_le _
    obtain ⟨y,hy⟩ := exists_add_of_le hu
    rw [hy,pay_add,pay_one] at he
    have hw := (h i).1
    have hw' : w i ≤ 6 := by
      have h12 : w i ≠ 12 := by
        intro eq
        exact hn ⟨_,hu,(pay_one w i).trans eq⟩
      have hd := listed (h i)
      obtain ⟨j,hj⟩ := hd
      rw [←hj] at h12 ⊢
      fin_cases j <;> first | contradiction | decide
    have hle : y ≤ x := by
      rw [hy]
      exact le_add_self
    have hny : ¬twelve w y := by
      rintro ⟨u,huy,e⟩
      exact hn ⟨u,huy.trans hle,e⟩
    obtain ⟨u,hu',ha,hb⟩ := ih (Joint.pay w y) (by omega) y hny rfl (by omega)
    exact ⟨u,hu'.trans hle,ha,hb⟩

theorem raw_cut (w : σ → ℕ) (h : ∀ i,denom (w i)) (x : σ → ℕ)
    (n : ℕ) (hn : 1 ≤ n) (hc : Joint.pay w x ≤ 12*(n+1)) :
    ∃ u v, u+v=x ∧ Joint.pay w u ≤ 12 ∧ Joint.pay w v ≤ 12*n := by
  by_cases hx : twelve w x
  · obtain ⟨u,hu,he⟩ := hx
    obtain ⟨v,hv⟩ := exists_add_of_le hu
    rw [hv,pay_add] at hc
    exact ⟨u,v,hv.symm,he.le,by omega⟩
  have hm := raw_bound w h x hx
  obtain ⟨u,hu,ha,hb⟩ := greedy w h x hx (Joint.pay w x-12) (Nat.sub_le _ _)
  obtain ⟨v,hv⟩ := exists_add_of_le hu
  have he : Joint.pay w x=Joint.pay w u + Joint.pay w v := by rw [hv,pay_add]
  exact ⟨u,v,hv.symm,by omega,by omega⟩

end Persist.Twelve.Pack
