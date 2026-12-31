import UyLayout

noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open PowerSeries

open Range
def Common (h m d : ℕ) (s : Requests) :=
  ∃ (Q : Body) (b : ℕ), Realizes Q d b ∧ 0 < b ∧
    ∀ u∈s, ∃ (P : Body) (a : ℕ), Realizes P d a ∧ 0 < a ∧
      (a:ℤ)-b=u.1 ∧ Seen h P Q (q^m*u.2)

theorem Layout.common {h m d : ℕ} {s : Requests} (g : Layout h m d s) :
    Common h m d s := by
  obtain ⟨Q,b,hq,hb,select⟩ := g
  refine ⟨Q,b,hq,hb,?_⟩
  intro u hu
  obtain ⟨P,a,hp,ha,eq,hf⟩ := select u hu
  exact ⟨P,a,hp,ha,eq,hf.seen hp hq⟩

/-- The shift and threshold are selected before the common reference.
All requests share that reference, including in larger dimensions. -/
theorem universal (h : ℕ) (hh : 1 ≤ h) (s : Requests)
    (he : ∀ u∈s, u.2.eval 1=0) (N : ℕ) :
    ∃ m≥N, ∃ d₀, ∀ d≥d₀, Common h m d s := by
  let H := max (max h N) (s.sup fun e => e.2.natDegree)
  have h₀ : h≤H := le_trans (le_max_left ..) (le_max_left ..)
  have h₁ : N≤H := le_trans (le_max_right ..) (le_max_left ..)
  have hs (u : ℤ × Pol) (hu : u∈s) : CanMake h u.1 (q^(cap H)*u.2) := by
    apply can_make hh h₀ _ _ (he u hu)
    have hl := Finset.le_sup (f:=fun e : ℤ × Pol => e.2.natDegree) hu
    exact hl.trans ((le_max_right _ _).trans (cap_large H))
  obtain ⟨d₀,w⟩ := assemble _ _ _ hs
  refine ⟨cap H,h₁.trans (cap_large H),d₀,?_⟩
  intro d hd
  have g := (w.pad (d-d₀)).common
  rwa [Nat.add_sub_of_le hd] at g

end Persist.Horizon.Book
