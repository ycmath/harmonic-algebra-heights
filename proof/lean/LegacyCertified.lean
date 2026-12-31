import LegacyPair
import LegacySeed

noncomputable section
namespace Persist.Horizon.Audit.Legacy
open GeoJoin Harmonic Growth CentralJoin Reader
open scoped Classical ENat
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
open Finset
open Persist.Twelve.Corner in
lemma polesSeed (t : Persist.Twelve.Data) (s : Bool) :
    PolesAt (Twelve.body t s) (4+t.k+t.l) := by
  have hd : 4+t.k+t.l = Fintype.card (Twelve.Reg t)+1 := by rw [reg_count]; omega
  rw [hd]
  refine ⟨horizontal t s :: (univ : Finset (Twelve.Reg t)).toList.map (radix t s),
    Twelve.LegacyTop.numerator t s,?_,?_,(Twelve.LegacyTop.body_numerator t s).bound,?_⟩
  · simp
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hor_pos t s
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    exact rad_pos t s i
  rw [denomList_cons,denomList,List.map_map,Finset.prod_map_toList]
  exact Twelve.LegacyTop.body_clearing t s

theorem certified {P : Body} (m : Generated P) :
    (∃ a, Reader.Certified P (dim P) a) ∧ PolesAt P (dim P) := by
  induction m with
  | seed t s =>
    have hc : Reader.Certified (Twelve.body t s) (4+t.k+t.l) (if s then 1 else 0) :=
      ⟨Twelve.Match.legal t s,Twelve.LegacyTop.seed t s⟩
    exact ⟨⟨_,hc.actual_dimension⟩,by rw [hc.real.2.2.1]; exact polesSeed t s⟩
  | insert v _ _ p q =>
    obtain ⟨⟨a,ha⟩,lp⟩ := p
    obtain ⟨⟨b,hb⟩,lq⟩ := q
    have hm := ha.insert hb v
    refine ⟨⟨a+b,hm.actual_dimension⟩,?_⟩
    rw [hm.real.2.2.1]
    exact lp.insert lq v (Joint.Trade.Threshold.from_realizes hb.real)

variable {P : Body} {d a : ℕ}

theorem record (m : Generated P) (h : Realizes P d a) : Reader.Certified P d a ∧ PolesAt P d := by
  obtain ⟨⟨b,c⟩,w⟩ := certified m
  have e : b=a := (Exhibits.unique c.real.2.2.2.2.2.2.2 h.2.2.2.2.2.2.2).1
  rw [e,h.2.2.1] at c
  exact ⟨c,h.2.2.1 ▸ w⟩

end Persist.Horizon.Audit.Legacy
