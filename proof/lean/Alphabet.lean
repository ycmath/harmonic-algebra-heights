import SingleSize
import WmLinear

/-! A finite-alphabet lower bound, even with the common side information.
    This is a bound on the number of distinguishable messages,
    not on time, arithmetic operations, or oracle implementation. -/
noncomputable section
namespace Persist.Horizon.Audit.Cycle
open Polynomial
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 180000
open GeoJoin Reeve Growth CentralJoin Reader
open scoped Classical
variable {P : Body} {d a : ℕ} {N D : BiPoly}

open Harmonic Book

def Side (n : ℕ) (P Q : Body) : Prop :=
    Joint.Shared P Q ∧
    (∀ r, r ≤ n → row P r = row Q r) ∧
    (∀ r, r ≤ n+1 → cf r (Growth.series true P) = cf r (Growth.series true Q)) ∧
    (∀ r j, 0 < r → r ≤ n →
        Module.finrank ℝ (old P r j) = Module.finrank ℝ (old Q r j))

variable {R Q : Body} {n b : ℕ} {A : Type}

lemma refl (p : Realizes P d a) : Side n P P :=
  ⟨Joint.shared p p (fun _ => rfl) (fun _ _ _ => rfl),fun _ _ => rfl,fun _ _ => rfl,
    fun _ _ _ _ => rfl⟩

lemma common (p : Realizes P d a) (q : Realizes Q d b)
    (h : Side n P R) (g : Side n Q R) : Side n P Q :=
  ⟨Joint.shared p q (fun i => (h.1.1 i).trans (g.1.1 i).symm)
    (fun i j e => (h.1.2.2.2.2 i j e).trans (g.1.2.2.2.2 i j e).symm),
   fun i e => (h.2.1 i e).trans (g.2.1 i e).symm,
   fun i e => (h.2.2.1 i e).trans (g.2.2.1 i e).symm,
   fun i j u v => (h.2.2.2 i j u v).trans (g.2.2.2 i j u v).symm⟩

/-- Arbitrary messages, with no restriction on their computation. -/
def Enough (n d : ℕ) (send : Body → A) : Prop :=
    ∀ P Q a b, Family P → Family Q → Realizes P d a → Realizes Q d b →
      Side n P Q → send P = send Q → a=b

theorem upper (n d : ℕ) :
    Enough n d (signal d) ∧ alphabet d ≤ 9*(d/12)+3 := by
  refine ⟨?_,alphabet_bound d⟩
  intro P Q a b p q ha hb _ e
  exact signal_separates p q ha hb e

theorem lower (n : ℕ) (hn : 1 ≤ n) :
    ∃ E d₀ : ℕ, 0 < E ∧ ∀ d ≥ d₀, ∀ (B : Type) [Fintype B] (send : Body → B),
      Enough n d send → (d-d₀)/E+1 ≤ Fintype.card B := by
  obtain ⟨E,d₀,hE,h⟩ := Amplify.linear_ambiguity n hn
  refine ⟨E,d₀,hE,?_⟩
  intro d hd B _ send ok
  obtain ⟨Q,b,q,hq,_,hs⟩ := h d hd
  let m := (d-d₀)/E
  have all (i : Fin (m+1)) :
      ∃ P, Family P ∧ Realizes P d (b+i.val) ∧ Side n P Q := by
    by_cases hz : i.val=0
    · rw [hz,Nat.add_zero]
      exact ⟨Q,q,hq,refl hq⟩
    obtain ⟨P,p,hp,s,c,o,r,_⟩ :=
      hs i.val (by omega) (Nat.le_of_lt_succ i.isLt)
    exact ⟨P,p,hp,s,c,o,r⟩
  choose P g using all
  have inj : Function.Injective (fun i => send (P i)) := by
    intro i j he
    have heq := ok (P i) (P j) _ _ (g i).1 (g j).1 (g i).2.1 (g j).2.1
      (common (g i).2.1 (g j).2.1 (g i).2.2 (g j).2.2) he
    exact Fin.ext (Nat.add_left_cancel heq)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj

end Persist.Horizon.Audit.Cycle
