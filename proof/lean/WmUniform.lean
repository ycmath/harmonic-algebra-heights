import WmIntervals
import WmReadback

noncomputable section
namespace Persist.Horizon.Book.Amplify
open GeoJoin Harmonic Finset Growth CentralJoin Range PowerSeries
open Paired
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

/-- At each response its specified shape fixes the closed and interior
    prefixes and the low product ranks, regardless of the choice of i. -/
theorem uniform_intervals (J : Property) [Closed J] (n : ℕ) (hn : 1≤n) :
    ∃ E A : ℕ, 0 < E ∧ ∀ (s : Demands), (∀ u∈s, Conforming n u.2) →
      ∀ m ≥ threshold n s, ∃ d₀ b₀ : ℕ, ∀ k : ℕ, ∀ b ≥ b₀+k*A,
      ∀ d ≥ d₀+k*E+(b-(b₀+k*A))*6, 0 < b ∧ ∃ Q : Body,
      J Q d b ∧ Realizes Q d b ∧ ∀ u∈s, ∀ i : ℕ, i≤k →
        ∃ (P : Body) (a : ℕ), J P d a ∧ Realizes P d a ∧ 0 < a ∧ (a:ℤ)-b = u.1+i ∧
        Joint.Shared P Q ∧
        agree n (grades P * inv (grades Q)) (1+C (q^m)*u.2) ∧
        agree n (grades P) (grades Q * targetSeries m u.2) ∧
        agree (n+1) (Growth.series true P) (Growth.series true Q * targetSeries m u.2) ∧
        ∀ r j, 0 < r → r≤n →
         (Module.finrank ℝ (old P r j) : ℤ) - Module.finrank ℝ (old Q r j) =
         (q^m * cf r (grades Q * u.2)).coeff j := by
  obtain ⟨e,A,y⟩ := Booster.one (J:=J) n
  refine ⟨e+1,A,by omega,?_⟩
  intro s hs m hm
  obtain ⟨d₀,b₀,w⟩ := base (J:=J) hn hs hm
  refine ⟨d₀,b₀,?_⟩
  intro k b hb d hd
  let r := b-(b₀+k*A)
  have wide : Wide J n m (d₀+k*e+r*6) b k s := by
    have h := (w.repeat_boost y k).raise r
    rwa [mul_one,zero_add,show b₀+k*A+r=b by unfold r;omega] at h
  have lo : d₀+k*e+r*6 ≤ d := by
    rw [Nat.mul_add, Nat.mul_one] at hd
    unfold r
    omega
  have hw : Wide J n m d b k s := by
    have h := wide.pad (d-(d₀+k*e+r*6))
    rwa [Nat.add_sub_of_le lo] at h
  obtain ⟨hb',Q,hq,resp⟩ := hw
  refine ⟨hb',Q,hq.prop,hq.real,?_⟩
  intro u hu i hi
  obtain ⟨P,a,hp,ha,eq,hf⟩ := resp _ hu _ hi
  have e := hf.relation.rows hf.vanishes
  have h := Joint.shared hp.real hq.real hf.relation.ordinary hf.relation.same
  exact ⟨P,a,hp.prop,hp.real,ha,eq,h,checked_ratio.mp e,e,checked_interior hp.real hq.real e,checked_ranks h e⟩

end Persist.Horizon.Book.Amplify
