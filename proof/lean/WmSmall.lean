import WiProgram

noncomputable section
namespace Persist.Horizon.Book.Amplify
open GeoJoin Harmonic Finset Growth CentralJoin Range PowerSeries Paired
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

def twelve : Scale where
  level := 12
  big := le_rfl
  six := by decide
  regular i := i=1 ∨ i=2 ∨ i=6
  unit := by decide
  sixth := by decide
  admissible i h := by rcases h with rfl | rfl | rfl <;> decide
  ordered i j h g := by rcases h with rfl|rfl|rfl <;> rcases g with rfl|rfl|rfl <;> decide

section
local instance : Scale := twelve

def six : Data where
  k := 2
  l := 0
  a _ := 2
  q _ := 1
  p := Fin.elim0
  w := Fin.elim0
  total := by change (∑ _ : Fin 2, (2:ℕ)) = 12 - 8; simp
  aux := fun j => Fin.elim0 j
  ok := fun i => by
    have hd : denom 2 := two_denom
    simp only [amount, Fintype.sum_empty]
    exact pure_ok 2 hd
  straight := fun _ => Or.inr (Or.inl rfl)
  long := fun _ => by
    simp only [amount,Fintype.sum_empty]
    exact Or.inr (Or.inl rfl)
  small := fun j => Fin.elim0 j
  depth := fun j => Fin.elim0 j

theorem six_ok (J : Property) [Closed J] :
    Member J (body six true) 6 1 :=
  ⟨Match.legal six true,Closed.seed six true⟩
end
end Persist.Horizon.Book.Amplify
