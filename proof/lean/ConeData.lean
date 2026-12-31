import WmLinear

noncomputable section
namespace Persist.Horizon.Audit.Cone
open GeoJoin Harmonic MvPolynomial
open scoped Classical
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000

def energy {ι : Type} [Fintype ι] (e : ι → ℕ) (α : ι →₀ ℕ) : ℚ :=
  ∑ i, (α i : ℚ) / (e i : ℚ)

def Fits {ι : Type} [Fintype ι] (e : ι → ℕ) (J : Finset ι) (n : ℕ)
    (f : MvPolynomial ι ℝ) : Prop :=
  ∀ α, coeff α f ≠ 0 →
    energy e α ≤ (n : ℚ) ∧ (energy e α = (n : ℚ) → ∀ i ∈ J, α i = 0)

structure Chart (P : Body) (a : ℕ) where
  e : P.A → ℕ
  J : Finset P.A
  pos : ∀ i, 0 < e i
  count : J.card = a
  fit : ∀ n j, ∀ f ∈ part P n j, Fits e J n f
  present : ∀ i ∉ J, (X i : Form P) ^ (e i) ∈ part P 1 (e i)
  shifts : ∀ i ∈ J, ∀ m : ℕ, (X i : Form P) ^ (e i*m) ∈ part P (m+1) (e i*m)

end Persist.Horizon.Audit.Cone
