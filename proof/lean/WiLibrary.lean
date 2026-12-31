import WiActual

/-! Retain class membership on the common reference and every answer.
A common insertion preserves the prescribed quotient through height h. -/
noncomputable section
namespace Persist.Horizon.Book.Paired
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open PowerSeries Range

def PairIn (C : Property) (h m : ℕ) (z : ℤ) (p : PS) : Prop :=
  ∃ (P Q : Body) (d a b : ℕ), Member C P d a ∧ Member C Q d b ∧ (a:ℤ)-b=z ∧
    Recorded h P Q (targetSeries m p)

def LibraryIn (C : Property) (h m d : ℕ) (s : Demands) :=
  ∃ (Q : Body) (b : ℕ), Member C Q d b ∧ 0<b ∧
    ∀ u∈s, ∃ (P : Body) (a : ℕ), Member C P d a ∧ 0<a ∧
      (a:ℤ)-b=u.1 ∧ Printed h m P Q u.2

theorem prescription (C : Property) [Closed C] {h m : ℕ} [Stretch] (g : RoomFor h m)
    (hh : 1≤h) (z : ℤ) (p : PS) (hp : Conforming h p)
    (hc : Covered h m p) : PairIn C h m z p := by
  have e : h-1+1=h := by omega
  obtain ⟨t,ht,hw,hg,hs⟩ := prescribe_all g z p hp hc (h-1) e.le
  rw [e] at hs
  obtain ⟨P,Q,d,a,b,pp,qq,ho,eq,hj,gt⟩ := actual C ht
  have hl : silent 1 t := by
    intro i lo hi
    rw [show i=1 by omega,hs 1 le_rfl hh,target_first hp m]
  have h₀ := (rows_silent hj hl) 1 le_rfl
  have h₁ := shared_rows pp.real qq.real ho h₀ gt hg
  refine ⟨P,Q,d,a,b,pp,qq,eq.trans hw,ho,h₁.2.2.2.2,?_⟩
  rw [hj];exact hs

variable {C : Property} [Closed C]

theorem LibraryIn.add {h m d e b : ℕ} {s : Demands} (g : LibraryIn C h m d s)
    {R : Body} (hr : Member C R e b) : LibraryIn C h m (d+e) s := by
  obtain ⟨Q,c,hq,hc,responses⟩ := g
  let v : Q.V := hq.real.1.ne.some
  have qt := Joint.Trade.Threshold.from_realizes hr.real
  refine ⟨Vertex.S Q R v,c+b,hq.join hr v,by omega,?_⟩
  intro u hu
  obtain ⟨P,a,hp,ha,eg,hf⟩ := responses u hu
  let w : P.V := hp.real.1.ne.some
  refine ⟨Vertex.S P R w,a+b,hp.join hr w,by omega,by omega,?_⟩
  refine ⟨hf.vanishes,?_⟩
  simpa only [mul_one] using hf.relation.prod (Recorded.refl h R)
    (target_constant hf.vanishes _) (map_one _) w v qt qt

theorem LibraryIn.pad {h m d : ℕ} {s : Demands} (g : LibraryIn C h m d s)
    (r : ℕ) : LibraryIn C h m (d+r) s := by
  have p : Realizes GeoJoin.pure 0 0 := Joint.Trade.point_core.realizes
  have z : Member C (D GeoJoin.pure GeoJoin.pure) 1 0 :=
    ⟨Twelve.Join.padded p,Closed.segment⟩
  induction r with
  | zero => exact g
  | succ k ih => exact ih.add z

theorem LibraryIn.insert {h m d : ℕ} {s : Demands} (g : LibraryIn C h m d s)
    (u : ℤ × PS) (p : (Conforming h u.2 ∧ PairIn C h m u.1 u.2)) :
    ∃ D₀, LibraryIn C h m D₀ (insert u s) := by
  obtain ⟨Q,b,hq,hb,responses⟩ := g
  obtain ⟨h₀,R,T,e,a,c,hr,ht,eq,hf⟩ := p
  let w : Q.V := hq.real.1.ne.some
  have qt := Joint.Trade.Threshold.from_realizes ht.real
  refine ⟨d+e,Vertex.S Q T w,b+c,hq.join ht w,by omega,?_⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl|hs
  · refine ⟨Vertex.S Q R w,b+a,hq.join hr w,by omega,by omega,?_⟩
    refine ⟨h₀,?_⟩
    simpa only [one_mul] using (Recorded.refl h Q).prod hf (map_one _) (target_constant h₀ _) w w
      (Joint.Trade.Threshold.from_realizes hr.real) qt
  obtain ⟨P,y,hp,hy,ey,h₁⟩ := responses x hs
  let v : P.V := hp.real.1.ne.some
  refine ⟨Vertex.S P T v,y+c,hp.join ht v,by omega,by omega,?_⟩
  refine ⟨h₁.vanishes,?_⟩
  simpa only [mul_one] using h₁.relation.prod (Recorded.refl h T)
    (target_constant h₁.vanishes _) (map_one _) v w qt qt

theorem compile_all (h m : ℕ) (s : Demands)
    (hp : ∀ u∈s, (Conforming h u.2 ∧ PairIn C h m u.1 u.2)) : ∃ d, LibraryIn C h m d s := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨P,_,d,a,b,p,_,_,he,_⟩ := actual C (initial_mem h)
    change (a:ℤ)-b=1 at he
    exact ⟨d,P,a,p,by omega,by simp⟩
  | @insert x s hx ih =>
    obtain ⟨d,g⟩ := ih (fun i hi => hp i (mem_insert_of_mem hi))
    exact g.insert x (hp x (mem_insert_self ..))

end Persist.Horizon.Book.Paired
