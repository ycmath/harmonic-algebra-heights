import UyUniversal

noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open PowerSeries

theorem necessary {h m d : ℕ} {s : Requests} (p : Common h m d s) :
    ∀ u∈s, u.2.eval 1=0 := by
  obtain ⟨Q,b,_,_,gs⟩ := p
  intro u hu
  obtain ⟨P,_,_,_,_,g⟩ := gs u hu
  have hh := congrArg (Polynomial.eval (1:ℤ)) g.next_row
  rw [Polynomial.eval_sub,row_mass,row_mass,g.observed.1,sub_self,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_X,one_pow,one_mul] at hh
  exact hh.symm

/-- Exact finite interpolation, up to one common shift of the grades.
There is no constraint on the prescribed integral changes of obstruction. -/
theorem classification (h : ℕ) (hh : 1≤h) (s : Requests) :
    (∀ u∈s, u.2.eval 1=0) ↔
    ∀ N : ℕ, ∃ m≥N, ∃ d₀, ∀ d≥d₀, Common h m d s := by
  refine ⟨fun e => universal h hh s e,?_⟩
  intro e
  obtain ⟨_,_,d₀,H⟩ := e 0
  exact necessary (H d₀ le_rfl)

end Persist.Horizon.Book
