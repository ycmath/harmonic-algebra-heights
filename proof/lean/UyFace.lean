import UyFreedom

noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

open PowerSeries

open Range

/-- The two series are compared by their height logarithmic derivatives.
The common correction at a vertex cancels even for unequal choices of vertices. -/
structure Relative (h : ℕ) (P Q : Body) (f : Pol) : Prop where
  ordinary : Joint.Ordinary.Equal P Q
  shared : Sheets.same P Q
  low : ∀ i, 1 ≤ i → i ≤ h → cf i (jet (grades P) - jet (grades Q)) = 0
  next : cf (h+1) (jet (grades P) - jet (grades Q)) = ((h+1:ℕ):Pol) * f

section
variable {h d a b : ℕ} {P Q R T : Body} {f g : Pol}

theorem Relative.refl (h : ℕ) (P : Body) : Relative h P P 0 :=
  ⟨fun _=>rfl, fun _ _ _=>rfl, by simp,by simp⟩

theorem Relative.sum (p : Relative h P Q f) (q₀ : Relative h R T g)
    (v : P.V) (w : Q.V) (qr : Quant R) (qt : Quant T) :
    Relative h (Vertex.S P R v) (Vertex.S Q T w) (f+g) := by
  have s : Sheets.same (Vertex.S P R v) (Vertex.S Q T w) := by
    intro n j hn
    apply Int.ofNat_inj.mp
    apply sub_eq_zero.mp
    rw [Twelve.Join.delta v w qr qt n j hn,p.shared n j hn,q₀.shared n j hn,sub_self,
      sub_self,zero_add]
  have z : jet (grades (Vertex.S P R v)) - jet (grades (Vertex.S Q T w)) =
      (jet (grades P)-jet (grades Q)) + (jet (grades R)-jet (grades T)) := by
    rw [jet_vertex v qr,jet_vertex w qt]
    abel
  refine ⟨Twelve.Join.ordinary v w qr qt p.ordinary q₀.ordinary,s,?_,?_⟩
  · intro i l u
    rw [z,map_add,p.low _ l u,q₀.low _ l u,zero_add]
  rw [z,map_add,p.next,q₀.next,mul_add]

structure Seen (h : ℕ) (X Y : Body) (F : Pol) : Prop where
  observed : Joint.Shared X Y
  closed : Hidden.EqualTo X Y h
  interior : ∀ i, i ≤ h+1 → cf i (Growth.series true X) = cf i (Growth.series true Y)
  old_ranks : ∀ i j, 0 < i → i ≤ h →
    Module.finrank ℝ (old X i j)=Module.finrank ℝ (old Y i j)
  next_row : row X (h+1) - row Y (h+1)=F
  next_old : ∀ j, (Module.finrank ℝ (old X (h+1) j):ℤ) -
      Module.finrank ℝ (old Y (h+1) j)=F.coeff j

theorem Relative.seen (p : Relative h P Q f) (hp : Realizes P d a) (hq : Realizes Q d b) :
    Seen h P Q f := by
  have ho := Joint.shared hp hq p.ordinary p.shared
  let x : Trace := (0,0,jet (grades P)-jet (grades Q))
  have hr : jet (grades P)-jet (grades Q)=x.2.2 := rfl
  have hq₀ : silent h x := p.low
  have he := rows_silent hr hq₀
  have hc := (paid_rows hr hq₀).symm.trans p.next
  have eq : row P (h+1)-row Q (h+1)=f :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero h)) hc
  refine ⟨ho,he,?_,Hidden.old_equal ho he,eq,?_⟩
  · intro i hi
    rw [(Joint.Trade.Threshold.from_realizes hp).open_series,
        (Joint.Trade.Threshold.from_realizes hq).open_series]
    cases i with
    | zero => simp [cf]
    | succ k =>
      rw [cf,coeff_succ_X_mul,coeff_succ_X_mul]
      exact he _ (by omega)
  intro j
  rw [Hidden.old_rank ho (by omega),eq]
end

def CanMake (h : ℕ) (z : ℤ) (f : Pol) := ∃ (P Q:Body) (d a b:ℕ),
    Realizes P d a ∧ Realizes Q d b ∧ (a:ℤ)-b=z ∧ Relative h P Q f

theorem can_make {H h : ℕ} (hh : 1≤h) (hk : h≤H) (z : ℤ) (f : Pol)
    (he : f.eval 1=0) (hd : f.natDegree≤cap H) : CanMake h z (q^(cap H)*f) := by
  obtain ⟨t,ht,hw,hg,hs,hf⟩ := independent hh hk z (shift_allowed hh f he hd)
  obtain ⟨P,Q,d,a,b,hp,hq,ho,eq,hj,gt⟩ := actual ht
  have h₀ : Hidden.EqualTo P Q h := rows_silent hj hs
  have h₁ := shared_rows hp hq ho (h₀ 1 hh) gt hg
  refine ⟨P,Q,d,a,b,hp,hq,eq.trans hw,ho,h₁.2.2.2.2,?_,?_⟩
  · rw [hj];exact hs
  rw [hj,hf]

end Persist.Horizon.Book
