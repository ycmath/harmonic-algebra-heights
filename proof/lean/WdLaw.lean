import WdProgram

noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open PowerSeries

theorem Simultaneous.forces {n m d : ℕ} {s : Demands} (g : Simultaneous n m d s)
    (hn : 1≤n) : ∀ u∈s, Conforming n u.2 := by
  obtain ⟨Q,b,_,_,r⟩ := g
  intro u hu
  obtain ⟨P,_,_,_,_,h,f⟩ := r u hu
  exact force_zero hn h f

/-- Exact finite prescriptions after one common translation of all
grades. The height, all requests and any minimum shift are exogenous.
A reference simplex can depend on the shift and ambient dimension. -/
theorem finite_quotient (n : ℕ) (hn : 1 ≤ n) (s : Demands) :
    (∀ u∈s, Conforming n u.2) ↔
      ∃ m₀, ∀ m≥m₀, ∃ d₀, ∀ d≥d₀, Simultaneous n m d s := by
  refine ⟨fun hc => ⟨threshold n s,program n hn s hc⟩,?_⟩
  rintro ⟨m₀,w⟩
  obtain ⟨d₀,h⟩ := w m₀ le_rfl
  exact (h d₀ le_rfl).forces hn

/-- Expanded mathematical interface with no predicates for the
allowed inputs or the success of the observation. -/
theorem quotient_law (n : ℕ) (hn : 1 ≤ n) (s : Finset (ℤ × PowerSeries (Polynomial ℤ))) :
    (∀ u∈s, PowerSeries.coeff 0 u.2=0 ∧ PowerSeries.coeff 1 u.2=0 ∧
      ∀ i, i≤n → (PowerSeries.coeff i u.2).eval 1=0) ↔
    ∃ m₀, ∀ m≥m₀, ∃ d₀, ∀ d≥d₀, ∃ (Q : Body) (b : ℕ),
      Realizes Q d b ∧ 0 < b ∧ ∀ u∈s, ∃ (P : Body) (a : ℕ),
      Realizes P d a ∧ 0 < a ∧ (a:ℤ)-b=u.1 ∧
      Joint.Ordinary.polynomial P = Joint.Ordinary.polynomial Q ∧
      Joint.Ordinary.hstar P = Joint.Ordinary.hstar Q ∧
      (∀ i j, 0 < i → genCount P i j=genCount Q i j) ∧
      ∀ i, i≤n → cf i (grades P) =
         cf i (grades Q * (1+PowerSeries.C ((Polynomial.X:Pol)^m)*u.2)) := by
  constructor
  · intro hc
    obtain ⟨m₀,f⟩ := (finite_quotient n hn s).mp hc
    refine ⟨m₀,?_⟩
    intro m hm
    obtain ⟨d₀,g⟩ := f m hm
    refine ⟨d₀,?_⟩
    intro d hd
    obtain ⟨Q,b,hq,hb,gs⟩ := g d hd
    refine ⟨Q,b,hq,hb,?_⟩
    intro u hu
    obtain ⟨P,a,hp,ha,e,⟨_,eq,he,_,hh⟩,hs⟩ := gs u hu
    exact ⟨P,a,hp,ha,e,eq,he,hh,hs⟩
  rintro ⟨m,g⟩
  obtain ⟨d,gs⟩ := g m le_rfl
  obtain ⟨Q,b,hq,_,r⟩ := gs d le_rfl
  intro u hu
  obtain ⟨P,a,hp,_,_,eq,_,hh,he⟩ := r u hu
  have e : Joint.Ordinary.Equal P Q := by
    intro i
    apply Nat.cast_injective (R:=ℚ)
    rw [←Joint.Ordinary.polynomial_eval hp.1,←Joint.Ordinary.polynomial_eval hq.1,eq]
  exact force_zero hn (Joint.shared hp hq e hh) he

end Persist.Horizon.Book
