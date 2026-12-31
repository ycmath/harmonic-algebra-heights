import WdRun

noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open PowerSeries

open Range
structure Recorded (h : ℕ) (P Q : Body) (F : PS) : Prop where
  ordinary : Joint.Ordinary.Equal P Q
  same : Sheets.same P Q
  condition : ∀ i, 1 ≤ i → i≤h → cf i (jet (grades P)-jet (grades Q))=cf i (jet F)

variable {d h m : ℕ} {P Q U V : Body} {F G : PS}

theorem Recorded.refl (h : ℕ) (P : Body) : Recorded h P P 1 := by
  refine ⟨fun _ => rfl,fun _ _ _=>rfl,?_⟩
  intro i _ _
  simp [jet]

theorem Recorded.prod
    (u : Recorded h P Q F) (v : Recorded h U V G)
    (hF : constantCoeff F=1) (hG : constantCoeff G=1)
    (x : P.V) (y : Q.V) (a : Quant U) (b : Quant V) :
    Recorded h (Vertex.S P U x) (Vertex.S Q V y) (F*G) := by
  refine ⟨Twelve.Join.ordinary x y a b u.ordinary v.ordinary,?_,?_⟩
  · intro n j hn
    apply Int.ofNat_inj.mp
    apply sub_eq_zero.mp
    rw [Twelve.Join.delta x y a b n j hn,u.same n j hn,v.same n j hn,sub_self,
      sub_self,zero_add]
  have eq : jet (grades (Vertex.S P U x)) - jet (grades (Vertex.S Q V y)) =
      jet (grades P)-jet (grades Q)+(jet (grades U)-jet (grades V)) := by
    rw [jet_vertex x a,jet_vertex y b];abel
  intro i lo hi
  rw [eq,map_add,u.condition _ lo hi,v.condition _ lo hi,jet_mul _ _ hF hG,map_add]

theorem Recorded.rows {p : PS} (u : Recorded h P Q (targetSeries m p))
    (hp : Conforming h p) : RelativeRows h m P Q p :=
  agrees.rows (t:=(0,0,jet (grades P)-jet (grades Q))) u.condition (target_constant hp _) rfl

def ExistsPair (h m : ℕ) (z : ℤ) (p : PS) : Prop := ∃ (P Q : Body) (d a b : ℕ),
    Realizes P d a ∧ Realizes Q d b ∧ (a:ℤ)-b=z ∧ Recorded h P Q (targetSeries m p)

theorem realizes_prescription [Stretch] (g : RoomFor h m)
    (hh : 1≤h) (z : ℤ) (p : PS) (hp : Conforming h p)
    (hc : Covered h m p) : ExistsPair h m z p := by
  have e : h-1+1=h := by omega
  obtain ⟨t,ht,hw,hg,hs⟩ := prescribe_all g z p hp hc (h-1) e.le
  rw [e] at hs
  obtain ⟨P,Q,d,a,b,pp,qq,ho,eq,hj,gt⟩ := actual ht
  have hl : silent 1 t := by
    intro i lo hi
    rw [show i=1 by omega,hs 1 le_rfl hh,target_first hp m]
  have h₀ := (rows_silent hj hl) 1 le_rfl
  have h₁ := shared_rows pp qq ho h₀ gt hg
  refine ⟨P,Q,d,a,b,pp,qq,eq.trans hw,ho,h₁.2.2.2.2,?_⟩
  rw [hj];exact hs

end Persist.Horizon.Book
