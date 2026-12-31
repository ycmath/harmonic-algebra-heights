import PersDimBasis
import PersJoin

/-! Canonical multiplicities and the actual sum of their lattice points. -/
noncomputable section
namespace Persist.Extension
open GeoJoin Finset
open scoped Classical
set_option maxHeartbeats 1600000

variable {P : Body} {r n m : ℕ} {h x y : Pt P}

def Splits (P : Body) (n : ℕ) (x : Pt P) :=
  ∃ f : Fin n → Pt P, (∀ i, inside P 1 (f i)) ∧ ∑ i, f i=x

lemma Splits.valid (hx : Splits P n x) : inside P n x := by
  obtain ⟨f,hf,rfl⟩ := hx
  exact inside_sum hf

lemma Splits.add (hx : Splits P n x) (hy : Splits P m y) : Splits P (n+m) (x+y) := by
  obtain ⟨f,hf,rfl⟩ := hx
  obtain ⟨g,hg,rfl⟩ := hy
  refine ⟨Fin.append f g,?_,?_⟩
  · intro i
    induction i using Fin.addCases with
    | left i => simpa using hf i
    | right i => simpa using hg i
  · simp [Fin.sum_univ_add]

end Persist.Extension
