import UrPaid

/-! The same positive obstruction can be added on both sides without
altering a trace. This lets both resulting simplices fail reciprocity. -/
noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 220000

variable {d n : ℕ} {t : Trace}

theorem Actual.positive (h : Actual d t) (hw : t.1=1) :
    ∃ (P Q : Body) (r a : ℕ), 0 < a ∧ Realizes P r (a+1) ∧ Realizes Q r a ∧
      Joint.Ordinary.Equal P Q ∧ jet (grades P)-jet (grades Q) = t.2.2 ∧
      ∀ i j, 2 ≤ i → (genCount P i j:ℤ)-genCount Q i j =
        (q^(d*(i-2))*t.2.1).coeff j := by
  obtain ⟨P,Q,r,a,b,hp,hq,ho,hη,hj,hg⟩ := h
  have he : a+a=b+a+1 := by omega
  let v : P.V := hp.1.ne.some
  let w : Q.V := hq.1.ne.some
  have qP := Joint.Trade.Threshold.from_realizes hp
  refine ⟨Vertex.S P P v,Vertex.S Q P w,r+r,b+a,by omega,?_,
    Twelve.Join.joined w hq hp,Twelve.Join.ordinary v w qP qP ho (fun _ => rfl),?_,?_⟩
  · rw [←he]
    exact Twelve.Join.joined v hp hp
  · rw [jet_vertex v qP,jet_vertex w qP,←hj]
    abel
  intro i j hi
  rw [Twelve.Join.delta v w qP qP i j (by omega),sub_self,add_zero,hg _ _ hi]

lemma shared_rows {P Q : Body} {r a b : ℕ}
    (hp : Realizes P r a) (hq : Realizes Q r b)
    (ho : Joint.Ordinary.Equal P Q) (h1 : row P 1 = row Q 1)
    (ht : ∀ i j, 2 ≤ i → (genCount P i j : ℤ) - genCount Q i j =
      (q^(d*(i-2))*t.2.1).coeff j)
    (hg : t.2.1 = 0) : Joint.Shared P Q := by
  apply Joint.shared hp hq ho
  intro i j hi
  apply Int.ofNat_inj.mp
  by_cases he : i=1
  · subst i
    rw [←Half.coeff_row,←Half.coeff_row,Half.row_one,Half.row_one]
    exact congrArg (fun u : Pol => u.coeff j) h1
  have hz := ht i j (by omega)
  rw [hg,mul_zero,Polynomial.coeff_zero,sub_eq_zero] at hz
  exact hz

def PolyConclusion (n : ℕ) (f : Pol) : Prop :=
  ∃ (P Q : Body) (d a : ℕ), Realizes P d (a+1) ∧ Realizes Q d a ∧
    Joint.Shared P Q ∧ Hidden.EqualTo P Q n ∧
    (∀ i r, 0 < i → i ≤ n → Module.finrank ℝ (old P i r)=Module.finrank ℝ (old Q i r)) ∧
    row P (n+1)-row Q (n+1)=f ∧
    (∀ r, (Module.finrank ℝ (old P (n+1) r):ℤ) - Module.finrank ℝ (old Q (n+1) r) =
      f.coeff r) ∧ 0 < a

theorem conclude_poly {d M B n : ℕ} {t : Trace} {f : Pol}
    (hn : 1 ≤ n) (ht : t ∈ Cells d M B) (hw : t.1 = 1) (hg : t.2.1=0)
    (hs : silent n t) (he : cf (n+1) t.2.2 = ((n+1:ℕ):Pol)*f) :
    PolyConclusion n f := by
  obtain ⟨P,Q,r,a,ha,hp,hq,ho,hj,hc⟩ := (actual ht).positive hw
  have hh := rows_silent hj hs
  have hshare := shared_rows hp hq ho (hh 1 hn) hc hg
  have hcoef := (paid_rows hj hs).symm.trans he
  have hrow : row P (n+1)-row Q (n+1)=f :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) hcoef
  refine ⟨P,Q,r,a,hp,hq,hshare,hh,Hidden.old_equal hshare hh,hrow,?_,ha⟩
  intro j
  rw [Hidden.old_rank hshare (by omega),hrow]

end Persist.Horizon.Book
