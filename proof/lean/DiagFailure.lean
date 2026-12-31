import DiagRequest

noncomputable section
namespace Persist.Horizon.Audit.Diagonal
open GeoJoin Harmonic Growth CentralJoin Reader
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 230000

open PowerSeries Book
variable {n m : ℕ} {P Q : Body}

def Universal (n m : ℕ) : Prop :=
    ∀ S : Demands, (∀ u ∈ S, Conforming n u.2) →
      ∃ d₀, ∀ d ≥ d₀, Reader.Simultaneous n m d S

lemma impossible_of_divides (hn : 2 ≤ n) (hm : m ≤ n+1)
    (dv : ∀ (P Q : Body) (d a b : ℕ), Family P → Family Q →
       Realizes P d a → Realizes Q d b →
       (∀ i, i<n → row P i = row Q i) →
       (n.factorial:ℤ) ∣ (row P n-row Q n).coeff (n+1)) :
    ∀ d, ¬Reader.Simultaneous n m d {(0,narrow n m)} := by
  rintro d ⟨Q,b,q,hq,_,h⟩
  obtain ⟨P,a,p,hp,_,_,_,hf⟩ := h (0,narrow n m) (Finset.mem_singleton_self _)
  obtain ⟨eq,he⟩ := effect hm hf
  have bad := dv P Q d a b p q hp hq eq
  rw [he,dvd_neg] at bad
  have ht : n.factorial ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using bad)
  have w := Nat.factorial_le hn
  rw [Nat.dvd_one.mp ht] at w
  exact (by decide : ¬(2:ℕ).factorial ≤ 1) w

lemma universal_fails (hn : 2 ≤ n)
    (h : ∀ d, ¬Reader.Simultaneous n m d {(0,narrow n m)}) :
    ¬ Universal n m := by
  intro hu
  have ok : ∀ u ∈ ({(0,narrow n m)} : Demands), Conforming n u.2 := by
    intro u e
    rw [Finset.mem_singleton.mp e]
    exact valid hn m
  obtain ⟨d₀,h₀⟩ := hu _ ok
  exact h d₀ (h₀ d₀ le_rfl)

theorem high (hn : 2 ≤ n) (hm : 6*(48*(n+2))^(4*n+9) ≤ m) :
    Universal n m :=
  fun S h => (uniform_threshold n (by omega) m hm S).mp h
end Persist.Horizon.Audit.Diagonal
