import WjFinal
import WmSmall

noncomputable section
namespace Persist.Horizon.Reader
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

theorem axes_min [c : Scale] (t : Data) : 2 ≤ t.k := by
  have hh := t.total
  have hl := L_big
  have ht := six_dvd
  by_contra! he
  by_cases h0 : t.k=0
  · haveI : IsEmpty (Fin t.k) := ⟨fun i => by have hi := i.isLt;omega⟩
    rw [Finset.sum_of_isEmpty] at hh
    omega
  let i : Fin t.k := ⟨0,by omega⟩
  have hs : (∑ j,t.a j)=t.a i := by
    apply Finset.sum_eq_single_of_mem i (mem_univ i)
    intro j _ hj
    exact False.elim (hj (Fin.ext (by have := j.isLt;change j.val=0;omega)))
  rw [hs] at hh
  have hc := (c.admissible _ (t.straight i)).2.2
  change t.a i=c.level-8 at hh
  change 12≤c.level at hl
  change 6∣c.level at ht
  omega

theorem Family.size {P : Body} (g : Family P) :
    ∃ a, Certified P (dim P) a ∧ 6*a ≤ dim P := by
  induction g with
  | point =>
    refine ⟨0,Certified.point.actual_dimension,by simp⟩
  | seed t s =>
    have hc := Certified.seed t s
    refine ⟨_,hc.actual_dimension,?_⟩
    rw [hc.real.2.2.1]
    have := axes_min t
    split <;> omega
  | insert v _ _ p q =>
    obtain ⟨a,ha,ea⟩ := p
    obtain ⟨b,hb,eb⟩ := q
    have hx := ha.insert hb v
    refine ⟨_,hx.actual_dimension,?_⟩
    rw [hx.real.2.2.1]
    omega
  | double _ _ p q =>
    obtain ⟨a,ha,ea⟩ := p
    obtain ⟨b,hb,eb⟩ := q
    have hx := ha.double hb
    refine ⟨_,hx.actual_dimension,?_⟩
    rw [hx.real.2.2.1]
    omega

theorem bound {P : Body} {d a : ℕ} (g : Family P) (p : Realizes P d a) : 6*a≤d := by
  obtain ⟨u,r,h⟩ := g.size
  have e : a=u := (Exhibits.unique p.2.2.2.2.2.2.2 r.real.2.2.2.2.2.2.2).1
  rwa [e,←p.2.2.1]

end Persist.Horizon.Reader
