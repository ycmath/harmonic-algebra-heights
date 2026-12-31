import WdPair

noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open PowerSeries
abbrev Demands := Finset (ℤ × PS)
structure Printed (h m : ℕ) (P Q : Body) (p : PS) : Prop where
  vanishes : Conforming h p
  relation : Recorded h P Q (targetSeries m p)

/-- A single reference fixes the dimension, the ordinary polynomial,
all generators and the observed graded rows of the entire menu. -/
def Library (h m d : ℕ) (s : Demands) :=
  ∃ (Q : Body) (b : ℕ), Realizes Q d b ∧ 0<b ∧
    ∀ u∈s, ∃ (P : Body) (a : ℕ), Realizes P d a ∧ 0<a ∧
      (a:ℤ)-b=u.1 ∧ Printed h m P Q u.2

theorem Library.add {h m d e b : ℕ} {s : Demands} (g : Library h m d s)
    {R : Body} (hr : Realizes R e b) : Library h m (d+e) s := by
  obtain ⟨Q,c,hq,hc,responses⟩ := g
  let v : Q.V := hq.1.ne.some
  have qt := Joint.Trade.Threshold.from_realizes hr
  refine ⟨Vertex.S Q R v,c+b,Twelve.Join.joined v hq hr,by omega,?_⟩
  intro u hu
  obtain ⟨P,a,hp,ha,eg,hf⟩ := responses u hu
  let w : P.V := hp.1.ne.some
  refine ⟨Vertex.S P R w,a+b,Twelve.Join.joined w hp hr,by omega,by omega,?_⟩
  refine ⟨hf.vanishes,?_⟩
  simpa only [mul_one] using hf.relation.prod (Recorded.refl h R)
    (target_constant hf.vanishes _) (map_one _) w v qt qt

theorem Library.pad {h m d : ℕ} {s : Demands} (g : Library h m d s)
    (r : ℕ) : Library h m (d+r) s := by
  have p : Realizes GeoJoin.pure 0 0 := Joint.Trade.point_core.realizes
  have z : Realizes (D GeoJoin.pure GeoJoin.pure) 1 0 := Twelve.Join.padded p
  induction r with
  | zero => exact g
  | succ k ih => exact ih.add z

theorem Library.insert {h m d : ℕ} {s : Demands} (g : Library h m d s)
    (u : ℤ × PS) (p : (Conforming h u.2 ∧ ExistsPair h m u.1 u.2)) :
    ∃ D₀, Library h m D₀ (insert u s) := by
  obtain ⟨Q,b,hq,hb,responses⟩ := g
  obtain ⟨h₀,R,T,e,a,c,hr,ht,eq,hf⟩ := p
  let w : Q.V := hq.1.ne.some
  have qt := Joint.Trade.Threshold.from_realizes ht
  refine ⟨d+e,Vertex.S Q T w,b+c,Twelve.Join.joined w hq ht,by omega,?_⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl|hs
  · refine ⟨Vertex.S Q R w,b+a,Twelve.Join.joined w hq hr,by omega,by omega,?_⟩
    refine ⟨h₀,?_⟩
    simpa only [one_mul] using (Recorded.refl h Q).prod hf (map_one _) (target_constant h₀ _) w w
      (Joint.Trade.Threshold.from_realizes hr) qt
  obtain ⟨P,y,hp,hy,ey,h₁⟩ := responses x hs
  let v : P.V := hp.1.ne.some
  refine ⟨Vertex.S P T v,y+c,Twelve.Join.joined v hp ht,by omega,by omega,?_⟩
  refine ⟨h₁.vanishes,?_⟩
  simpa only [mul_one] using h₁.relation.prod (Recorded.refl h T)
    (target_constant h₁.vanishes _) (map_one _) v w qt qt

theorem compile_all (h m : ℕ) (s : Demands)
    (hp : ∀ u∈s, (Conforming h u.2 ∧ ExistsPair h m u.1 u.2)) : ∃ d, Library h m d s := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨P,_,d,a,b,p,_,_,he,_⟩ := actual (initial_mem h)
    change (a:ℤ)-b=1 at he
    exact ⟨d,P,a,p,by omega,by simp⟩
  | @insert x s hx ih =>
    obtain ⟨d,g⟩ := ih (fun i hi => hp i (mem_insert_of_mem hi))
    exact g.insert x (hp x (mem_insert_self ..))

end Persist.Horizon.Book
