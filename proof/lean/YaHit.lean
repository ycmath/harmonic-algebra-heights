import YaData
import ZaPack

noncomputable section
namespace Persist.Twelve
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

def hit {σ : Type} [Fintype σ] (cs : σ → Shape) (v : σ → ℕ) : Prop :=
  ∃ a b, a+b=v ∧ pay cs a = 12 ∧ pay cs a + pay cs b = pay cs v
def broken (t : Data) (s : Bool) (n : ℕ) (v : Label t) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a+b=n ∧
    ∃ u w : Label t, charge t s u ≤ 12*a ∧ charge t s w ≤ 12*b ∧ u+w=v

abbrev Labels (t : Data) (s : Bool) (n j : ℕ) :=
  {v : Label t // charge t s v ≤ 12*n ∧ size v=j}
abbrev Fresh (t : Data) (s : Bool) (n j : ℕ) :=
  {v : Label t // charge t s v ≤ 12*n ∧ size v=j ∧ ¬broken t s n v}

end Persist.Twelve
