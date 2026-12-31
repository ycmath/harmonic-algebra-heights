import UbGroup

/-! Packing over a scale. The ordinary lattice-point problem permits 2
and 3 together. A pile without a full bin then has mass at most L+1,
so one coin suffices to reduce it to a single bin. -/
noncomputable section
namespace Persist.Horizon.Pack
open Finset
open scoped Classical
variable [cap : Scale] {σ : Type} [Fintype σ]

theorem raw_cut (w : σ → ℕ) (h : ∀ i, denom (w i)) (x : σ → ℕ)
    (n : ℕ) (hn : 1 ≤ n) (hc : Joint.pay w x ≤ L*(n+1)) :
    ∃ u v, u+v=x ∧ Joint.pay w u ≤ L ∧ Joint.pay w v ≤ L*n := by
  by_cases hx : twelve w x
  · obtain ⟨u,hu,he⟩ := hx
    obtain ⟨v,hv⟩ := exists_add_of_le hu
    rw [hv,pay_add,Nat.mul_succ] at hc
    exact ⟨u,v,hv.symm,he.le,by omega⟩
  have hm : Joint.pay w x < L+2 := lt_of_not_ge (fun hp => hx (physical w h x hp))
  have hl : L ≤ L*n := by simpa using Nat.mul_le_mul_left L hn
  by_cases small : Joint.pay w x ≤ L
  · exact ⟨x,0,add_zero x,small,by simp [Joint.pay]⟩
  obtain ⟨i,hi,_⟩ := available w x (by omega)
  obtain ⟨v,hv⟩ := exists_add_of_le (single_le hi)
  rw [hv,pay_add,pay_one] at hm
  have hp := (h i).1
  refine ⟨Pi.single i 1,v,hv.symm,?_,by omega⟩
  rw [pay_one]
  exact Nat.le_of_dvd L_pos (h i).2.1

theorem passes (w : σ → ℕ) (h : ∀ i, denom (w i)) (x : σ → ℕ)
    (n : ℕ) (hc : Joint.pay w x ≤ L*n) :
    ∃ f : Fin n → σ → ℕ, (∑ i, f i)=x ∧ ∀ i, Joint.pay w (f i) ≤ L := by
  induction n generalizing x with
  | zero =>
    have hx : x=0 := by
      funext i
      have he : w i*x i ≤ Joint.pay w x :=
        single_le_sum (f:=fun j => w j*x j) (fun _ _ => Nat.zero_le _) (mem_univ i)
      rw [Nat.mul_zero] at hc
      exact (Nat.mul_eq_zero.mp (show w i*x i=0 by omega)).resolve_left (h i).1.ne'
    refine ⟨0,by simp [hx],fun i => Fin.elim0 i⟩
  | succ n ih =>
    by_cases he : n=0
    · subst n
      exact ⟨fun _ => x,by simp,fun _ => by simpa using hc⟩
    obtain ⟨u,v,hx,hu,hv⟩ := raw_cut w h x n (by omega) hc
    obtain ⟨f,hf,hg⟩ := ih v hv
    refine ⟨Fin.cons u f,?_,?_⟩
    · rw [Fin.sum_univ_succ]
      simpa only [Fin.cons_zero,Fin.cons_succ,hf] using hx
    intro i
    induction i using Fin.cases with
    | zero => exact hu
    | succ i => simpa only [Fin.cons_succ] using hg i

end Persist.Horizon.Pack
