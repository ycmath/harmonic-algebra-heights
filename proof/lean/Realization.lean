import HeightActual
import Many
import Moment

/-! All characterizations and prescribed observations concern the very same
    objects, not a pair found after changing any of the measurements. -/
noncomputable section
namespace Persist.Horizon.Audit.Cone
open GeoJoin Harmonic Growth CentralJoin Reader Book
open scoped Classical ENat
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000

structure Observed (P : Body) (d a : ℕ) : Prop where
  family : Family P
  body : Realizes P d a
  count : 6*a ≤ d
  minimum : IsLeast {r | Cleared (algebra P) r} a
  boundary : ∀ [Nonempty P.V], Boundary.Profile (Boundary.z P) d a
  height : IsGreatest (Boundary.principalHeights (algebra P)) (↑a+1)
  scalar : Cycle.Answer d (sample P 2 (Cycle.height d)) a
  first : ∀ p, Nat.Prime p → d+1 < p → Moment.Answer d p (Moment.reading P (p-1)) a

theorem observed {P : Body} {d a : ℕ} (p : Family P) (h : Realizes P d a) :
    Observed P d a := by
  have s := Cycle.signal_reads p h
  refine ⟨p,h,s.1,minimum p h,?_,(Boundary.height_and_repair p h).1,s,?_⟩
  · intro
    exact Boundary.principal p h
  intro ℓ hp hℓ
  exact ((Moment.single_moment p h.2.2.1 hp hℓ).2 a).mpr h.2.2.2.2.2.2.2

def Plan (n m d : ℕ) (s : Demands) : Prop :=
  ∃ (Q : Body) (b : ℕ), Observed Q d b ∧ 0 < b ∧
    ∀ u ∈ s, ∃ (P : Body) (a : ℕ), Observed P d a ∧ 0 < a ∧ (a:ℤ)-b=u.1 ∧
      Joint.Shared P Q ∧ RelativeRows n m P Q u.2 ∧
      (u.1 ≠ 0 → ¬ Nonempty ((algebra P) ≃+* (algebra Q)))

theorem plan_iff (n m d : ℕ) (s : Demands) :
    Plan n m d s ↔ Reader.Simultaneous n m d s := by
  constructor
  · rintro ⟨Q,b,q,hb,f⟩
    refine ⟨Q,b,q.family,q.body,hb,?_⟩
    intro u hu
    obtain ⟨P,a,p,ha,e,j,h,_⟩ := f u hu
    exact ⟨P,a,p.family,p.body,ha,e,j,h⟩
  rintro ⟨Q,b,q,hq,hb,f⟩
  refine ⟨Q,b,observed q hq,hb,?_⟩
  intro u hu
  obtain ⟨P,a,p,hp,ha,e,j,h⟩ := f u hu
  exact ⟨P,a,observed p hp,ha,e,j,h,fun hz => rings_differ p q hp hq (by omega)⟩

theorem prescription (n : ℕ) (hn : 1 ≤ n) :
    ∀ m ≥ 6 * (48 * (n+2)) ^ (4*n+9), ∀ s : Demands,
      (∀ u∈s, Conforming n u.2) ↔ ∃ d₀, ∀ d≥d₀, Plan n m d s := by
  intro m hm s
  simp only [plan_iff]
  exact uniform_threshold n hn m hm s

theorem low_prescription (n : ℕ) (hn : 1 ≤ n) :
    ∃ S : Finset (Uniform.Table n (Persist.Horizon.Range.minimal n)), ∀ s : Demands,
      (∀ u∈s, Conforming n u.2 ∧
        Uniform.code n (Persist.Horizon.Range.minimal n) u.2 ∈
          Submodule.span ℤ (↑S : Set (Uniform.Table n (Persist.Horizon.Range.minimal n)))) ↔
      ∃ d₀, ∀ d≥d₀, Plan n 0 d s := by
  simp only [plan_iff]
  exact Uniform.finite_classification n hn

end Persist.Horizon.Audit.Cone
