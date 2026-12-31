import DiagBlocks
import DiagFailure
import DiagPowerSharp
import DiagStable

noncomputable section
namespace Persist.Horizon.Audit.Diagonal
open GeoJoin Harmonic Growth CentralJoin Reader
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 230000

open Book
variable {n m d a b : ℕ} {P Q : Body}

/-- Geometric divisibility at the first grade left by interpolation.
    No equality of ordinary data or generators is assumed here. -/
theorem first_factorial (p : Family P) (q : Family Q)
    (hp : Realizes P d a) (hq : Realizes Q d b)
    (hn : 2 ≤ n) (eq : ∀ i, i<n → row P i = row Q i) :
    (n.factorial:ℤ) ∣ (row P n-row Q n).coeff (n+1) := by
  obtain ⟨l,hl⟩ := diagonal_product p
  obtain ⟨r,hr⟩ := diagonal_product q
  obtain ⟨u,v⟩ := first_diagonal hp hq hn eq
  rw [hl,hr] at v
  have x := factorial_step l r n hn (by rw [←hl,←hr]; exact u)
  rwa [v,dvd_neg] at x

theorem low (hn : 2 ≤ n) (hm : m ≤ n+1) :
    (Conforming n (narrow n m) ∧
    (∀ d, ¬Reader.Simultaneous n m d {(0,narrow n m)})) ∧ ¬Universal n m := by
  have h := impossible_of_divides hn hm
    (fun _ _ _ _ _ p q hp hq => first_factorial p q hp hq hn)
  exact ⟨⟨valid hn m,h⟩,universal_fails hn h⟩

def Threshold (n m : ℕ) := ∀ s ≥ m, Universal n s

theorem bracket (n : ℕ) (hn : 2 ≤ n) :
    ∃ m, IsLeast {v | Threshold n v} m ∧
      n+2 ≤ m ∧ m ≤ 6 * (48*(n+2))^(4*n+9) := by
  have up : Threshold n (6 * (48*(n+2))^(4*n+9)) := fun _ h => high hn h
  have ex : ∃ m, Threshold n m := ⟨_,up⟩
  let t := Nat.find ex
  have good : Threshold n t := Nat.find_spec ex
  refine ⟨t,⟨good,fun _ h => Nat.find_min' ex h⟩,?_,Nat.find_min' ex up⟩
  by_contra! hb
  exact (low hn (by omega : t ≤ n+1)).2 (good t le_rfl)
end Persist.Horizon.Audit.Diagonal
