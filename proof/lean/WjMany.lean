import WjFamily

/-! The finite menu of next-row differences remains in the same family,
with a common reference and all sufficiently large shifts. -/
noncomputable section
namespace Persist.Horizon.Reader
open GeoJoin Harmonic Finset Growth CentralJoin PowerSeries
open Book
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000

def Common (h m d : ℕ) (s : Requests) : Prop :=
  ∃ (Q : Body) (b : ℕ), Family Q ∧ Realizes Q d b ∧ 0 < b ∧
    ∀ u∈s, ∃ (P : Body) (a : ℕ), Family P ∧ Realizes P d a ∧ 0 < a ∧
      (a:ℤ)-b=u.1 ∧ Seen h P Q (q^m*u.2)

theorem Common.forget {h m d : ℕ} {s : Requests} (g : Common h m d s) :
    Book.Common h m d s := by
  obtain ⟨Q,b,_,hq,hb,gs⟩ := g
  refine ⟨Q,b,hq,hb,?_⟩
  intro u hu
  obtain ⟨P,a,_,r⟩ := gs u hu
  exact ⟨P,a,r⟩

theorem every_shift (h : ℕ) (hh : 1≤h) (s : Requests) :
    (∀ u∈s,u.2.eval 1=0) ↔
       ∃ m₀, ∀ m≥m₀, ∃ d₀, ∀ d≥d₀, Common h m d s := by
  constructor
  · intro ok
    have eq : ∀ v ∈ s.image (embed h), Conforming (h+1) v.2 := by
      intro v hv
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
      change Conforming _ (monomial _ _)
      unfold Conforming
      rw [cf,coeff_monomial,coeff_monomial,if_neg (by omega),if_neg (by omega)]
      refine ⟨rfl,rfl,fun i _ => ?_⟩
      rw [coeff_monomial]
      split
      · exact ok _ hu
      exact Polynomial.eval_zero
    obtain ⟨m₀,G⟩ := (finite_quotient (h+1) (by omega) _).mp eq
    refine ⟨m₀,?_⟩
    intro m hm
    obtain ⟨d₀,g⟩ := G m hm
    refine ⟨d₀,?_⟩
    intro d hd
    obtain ⟨Q,b,kq,hq,hb,resp⟩ := g d hd
    refine ⟨Q,b,kq,hq,hb,?_⟩
    intro u hu
    obtain ⟨P,a,kp,hp,ha,e,hs,hf⟩ := resp (embed h u) (mem_image_of_mem _ hu)
    exact ⟨P,a,kp,hp,ha,e,one_request hp hq hs hf⟩
  rintro ⟨m,f⟩
  obtain ⟨d,g⟩ := f m le_rfl
  exact necessary (g d le_rfl).forget

end Persist.Horizon.Reader
