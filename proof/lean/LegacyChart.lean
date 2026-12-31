import LegacyChartSeed
import LegacyGrammar

/-! The twelve-budget seeds are used on their original bodies, including
incomparable denominations. The structural recursion uses the supplied
vertex of each insertion. No Reader.Family assumption is made. -/
noncomputable section
namespace Persist.Horizon.Audit.Legacy
open GeoJoin Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000

theorem chart_realized {P : Body} (p : Generated P) :
    ∃ d a : ℕ, Realizes P d a ∧ Nonempty (Cone.Chart P a) := by
  induction p with
  | seed t s =>
    exact ⟨_,_,Twelve.Match.legal t s,⟨Twelve.LegacyChart.seed t s⟩⟩
  | insert v _ _ ih jh =>
    obtain ⟨d,a,hp,⟨cp⟩⟩ := ih
    obtain ⟨e,b,hq,⟨cq⟩⟩ := jh
    exact ⟨d+e,a+b,Twelve.Join.joined v hp hq,
      ⟨Cone.Atlas.vertex cp cq v (Joint.Trade.Threshold.from_realizes hq)⟩⟩

theorem chart {P : Body} {d a : ℕ} (p : Generated P)
    (h : CentralJoin.Realizes P d a) : Nonempty (Cone.Chart P a) := by
  obtain ⟨_,b,w,hb⟩ := chart_realized p
  have e : b=a := (Exhibits.unique w.2.2.2.2.2.2.2 h.2.2.2.2.2.2.2).1
  exact e ▸ hb

end Persist.Horizon.Audit.Legacy
