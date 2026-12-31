import UkJet

/-! Coefficient bounds only require upper bounds for the individual prices
and a lower bound for the cost of each activated block. -/
namespace Persist.Horizon.Book

def Fits (M B : ℕ) (l : Word) : Prop :=
  ∀ x ∈ l, 0 < x.1 ∧ x.1 ≤ M ∧ (x.2 = 0 ∨ (x.1 ∣ x.2 ∧ B ≤ x.2))

end Persist.Horizon.Book
