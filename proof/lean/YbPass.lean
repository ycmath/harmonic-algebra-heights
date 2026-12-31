import YbRaw

/-! Any profile of total charge at most 12n can be distributed over n
unit bins. The statement includes n=0 and an empty index type. -/
noncomputable section
namespace Persist.Twelve.Pack
open Finset
open scoped Classical
set_option maxHeartbeats 2000000
variable {σ : Type} [Fintype σ]

theorem passes (w : σ → ℕ) (h : ∀ i,denom (w i)) (x : σ → ℕ)
    (n : ℕ) (hc : Joint.pay w x ≤ 12*n) :
    ∃ f : Fin n → σ → ℕ, (∑ i, f i)=x ∧ ∀ i, Joint.pay w (f i) ≤ 12 := by
  induction n generalizing x with
  | zero =>
    have hx : x=0 := by
      funext i
      have he : w i*x i ≤ Joint.pay w x :=
        single_le_sum (f:=fun j => w j*x j) (fun _ _ => Nat.zero_le _) (mem_univ i)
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

end Persist.Twelve.Pack
