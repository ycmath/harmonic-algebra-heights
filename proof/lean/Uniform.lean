import UniformRows

/-! A grade threshold independent of every demand, including its degree.
The common reference and the dimension threshold may depend on the list
and on the shift. All witnesses are in Reader.Family. -/
noncomputable section
namespace Persist.Horizon.Audit
open GeoJoin Harmonic Finset Growth CentralJoin PowerSeries
open Book Book.Paired Range
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

variable {n m : ℕ} {s : Demands}

/-- Common reference and padding for any individually built menu,
including menus with a small or zero shift. -/
theorem compile_menu (h : ∀ u∈s, Conforming n u.2 ∧ PairIn Reader.membership n m u.1 u.2) :
    ∃ d₀, ∀ d≥d₀, Reader.Simultaneous n m d s := by
  obtain ⟨d₀,g⟩ := compile_all n m s h
  refine ⟨d₀,?_⟩
  intro d hd
  have e := (g.pad (d-d₀)).gives
  rw [Nat.add_sub_of_le hd] at e
  exact e

theorem uniform_program (hn : 1 ≤ n) (hm : minimal n ≤ m) (s : Demands) :
    (∀ u∈s, Conforming n u.2) ↔
      ∃ d₀, ∀ d≥d₀, Reader.Simultaneous n m d s := by
  constructor
  · intro hc
    exact compile_menu (fun u hu => ⟨hc _ hu, Uniform.uniform_pair hn hm u.1 (hc _ hu)⟩)
  rintro ⟨d₀,h⟩
  exact (h d₀ le_rfl).forget.forces hn

/-- Uniformity is outside the quantification over the finite list. -/
theorem uniform_threshold (n : ℕ) (hn : 1 ≤ n) :
    ∀ m ≥ 6 * (48 * (n+2)) ^ (4*n+9), ∀ s : Demands,
      (∀ u∈s, Conforming n u.2) ↔
      ∃ d₀, ∀ d≥d₀, Reader.Simultaneous n m d s :=
  fun _ hm s => uniform_program hn hm s

end Persist.Horizon.Audit
