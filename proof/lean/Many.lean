import Alphabet
import Intrinsic
import UniformGrades

/-! Three externally testable consequences: different ungraded rings,
linear ambiguity even for the underlying rings, and the simultaneous
change of the minimum under arbitrary high-grade perturbations. -/
noncomputable section
namespace Persist.Horizon.Audit.Cone
open GeoJoin Harmonic Growth CentralJoin Reader Book Finset
open scoped Classical
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000

variable {P Q : Body} {a b d n : ℕ}

theorem rings_differ (p : Family P) (q : Family Q)
    (h : Realizes P d a) (g : Realizes Q d b) (hne : a ≠ b) :
    ¬ Nonempty ((algebra P) ≃+* (algebra Q)) :=
  fun ⟨σ⟩ => hne (invariant p q h g σ)

/-- Many non-isomorphic abstract rings sharing all side information. -/
theorem many_rings (n : ℕ) (hn : 1 ≤ n) :
    ∃ E d₀ : ℕ, 0 < E ∧ ∀ d ≥ d₀,
    ∃ (b : ℕ) (P : Fin ((d-d₀)/E+1) → Body), 0 < b ∧
      (∀ i, Family (P i) ∧ Realizes (P i) d (b+i.val) ∧
        IsLeast {r | Cleared (algebra (P i)) r} (b+i.val)) ∧
      (∀ i j, Cycle.Side n (P i) (P j)) ∧
      (∀ i j, i ≠ j → ¬ Nonempty ((algebra (P i)) ≃+* (algebra (P j)))) ∧
      Function.Injective (fun i => Cycle.signal d (P i)) := by
  obtain ⟨E,d₀,hE,h⟩ := Amplify.linear_ambiguity n hn
  refine ⟨E,d₀,hE,?_⟩
  intro d hd
  obtain ⟨Q,b,q,hq,hb,hs⟩ := h d hd
  let m := (d-d₀)/E
  have all (i : Fin (m+1)) :
      ∃ P, Family P ∧ Realizes P d (b+i.val) ∧ Cycle.Side n P Q := by
    by_cases hz : i.val=0
    · rw [hz,Nat.add_zero]
      exact ⟨Q,q,hq,Cycle.refl hq⟩
    obtain ⟨P,p,hp,s,c,o,r,_⟩ :=
      hs i.val (by omega) (Nat.le_of_lt_succ i.isLt)
    exact ⟨P,p,hp,s,c,o,r⟩
  choose P g using all
  refine ⟨b,P,hb,fun i => ⟨(g i).1,(g i).2.1,minimum (g i).1 (g i).2.1⟩,
    fun i j => Cycle.common (g i).2.1 (g j).2.1 (g i).2.2 (g j).2.2,?_,?_⟩
  · intro i j hne
    exact rings_differ (g i).1 (g j).1 (g i).2.1 (g j).2.1
      (fun e => hne (Fin.ext (Nat.add_left_cancel e)))
  intro i j he
  exact Fin.ext (Nat.add_left_cancel
    (Cycle.signal_separates (g i).1 (g j).1 (g i).2.1 (g j).2.1 he))

end Persist.Horizon.Audit.Cone
