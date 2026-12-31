import WiLibrary

/-! Every sufficiently large common grade shift, followed by every
sufficiently large dimension, with the witnesses in a closed class. -/
noncomputable section
namespace Persist.Horizon.Book.Paired
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open PowerSeries Range

def SimultaneousIn (C : Property) (n m d : ℕ) (s : Demands) :=
  ∃ (Q : Body) (b : ℕ), C Q d b ∧ Realizes Q d b ∧ 0 < b ∧
    ∀ u ∈ s, ∃ (P : Body) (a : ℕ), C P d a ∧ Realizes P d a ∧ 0 < a ∧
      (a:ℤ)-b=u.1 ∧ Joint.Shared P Q ∧ RelativeRows n m P Q u.2

variable {C : Property} {n m d : ℕ} {s : Demands}

theorem LibraryIn.gives (g : LibraryIn C n m d s) : SimultaneousIn C n m d s := by
  obtain ⟨Q,b,hq,hb,selected⟩ := g
  refine ⟨Q,b,hq.prop,hq.real,hb,?_⟩
  intro u hu
  obtain ⟨P,a,hp,ha,eq,e,r⟩ := selected u hu
  exact ⟨P,a,hp.prop,hp.real,ha,eq,Joint.shared hp.real hq.real r.ordinary r.same,r.rows e⟩

theorem SimultaneousIn.forget (g : SimultaneousIn C n m d s) : Simultaneous n m d s := by
  obtain ⟨Q,b,_,hq,hb,selected⟩ := g
  refine ⟨Q,b,hq,hb,?_⟩
  intro u hu
  obtain ⟨P,a,_,rest⟩ := selected u hu
  exact ⟨P,a,rest⟩

theorem program (C : Property) [Closed C] (n : ℕ) (hn : 1≤n) (s : Demands)
    (hc : ∀ u∈s, Conforming n u.2) (m : ℕ) (hm : threshold n s ≤ m) :
    ∃ d₀, ∀ d≥d₀, SimultaneousIn C n m d s := by
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp hm
  obtain ⟨z,hz⟩ := scale_for n m h₀
  letI := z
  have hd (u : ℤ × PS) (hu : u∈s) : Covered n m u.2 := by
    intro i hi
    exact (Finset.le_sup (s:=Finset.range (n+1))
      (f:=fun j => (cf j u.2).natDegree) (mem_range.mpr (Nat.lt_succ_of_le hi))).trans
        ((Finset.le_sup (s:=s)
          (f:=fun v => (Finset.range (n+1)).sup fun j => (cf j v.2).natDegree) hu).trans h₁)
  obtain ⟨d₀,g⟩ := compile_all n m s fun u hu =>
    ⟨hc _ hu, prescription C hz hn u.1 u.2 (hc _ hu) (hd _ hu)⟩
  refine ⟨d₀,?_⟩
  intro d hs
  have e := (g.pad (d-d₀)).gives
  rwa [Nat.add_sub_of_le hs] at e

theorem finite_quotient (C : Property) [Closed C] (n : ℕ) (hn : 1 ≤ n) (s : Demands) :
    (∀ u∈s, Conforming n u.2) ↔
      ∃ m₀, ∀ m≥m₀, ∃ d₀, ∀ d≥d₀, SimultaneousIn C n m d s := by
  refine ⟨fun hc => ⟨threshold n s,program C n hn s hc⟩,?_⟩
  rintro ⟨m₀,w⟩
  obtain ⟨d₀,h⟩ := w m₀ le_rfl
  exact (h d₀ le_rfl).forget.forces hn

end Persist.Horizon.Book.Paired
