import Literal

noncomputable section
open GeoJoin Persist Persist.Horizon Persist.Horizon.Book
open Persist.CentralJoin Persist.Harmonic
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 240000

namespace RefereeAudit

/-- A direct version of the reading edition's transfer statement. No
    interior point of P is assumed, and the two rationality hypotheses
    are required only in the final clause. -/
theorem transfer {P Q : Body} (v : P.V) (p : Simple P) (q : Simple Q)
    (hp : GeoJoin.idp P) (hq : GeoJoin.idp Q) (hw : UnitWalls Q)
    (ho : insideOpen Q 1 0) :
    let S := Vertex.S P Q v
    Simple S ∧ GeoJoin.idp S ∧ dim S = dim P + dim Q ∧
    (∀ z, insideOpen S 1 z ↔ insideOpen P 1 (Vertex.fst P Q v z) ∧ Vertex.snd P Q v z = 0) ∧
    (UnitWalls P → UnitWalls S) ∧
    (∀ n j, 0<n → (genCount S n j:ℤ) =
      genCount P n j + (genCount Q n j:ℤ) - if n=1 ∧ j=0 then 1 else 0) ∧
    (∀ s, Growth.series s S =
      (1-PowerSeries.X) * Growth.series s P * Growth.series false Q) ∧
    (∀ s (h : Growth.RationalAt s P) (k : Growth.RationalAt false Q),
      ∃ g : Growth.RationalAt s S,
        Growth.amount s S g = Growth.amount s P h + Growth.amount false Q k) := by
  have centre := (Layers.interior_center Q q 1 (by decide) 0).mp ho
  have q' : Quant Q := ⟨q,hq,centre.imp (fun _ z => ⟨fun i => (z.1 i).le,z.2⟩),
    Joint.Trade.Threshold.threshold hw centre⟩
  have ps := Vertex.simple v p q'
  refine ⟨ps,Vertex.idp_S v q' hp,Vertex.dim_S v p q',?_,
    fun h => Twelve.Join.walls v h hw,Vertex.generator_law v q',?_,Vertex.amount_law v p q'⟩
  · intro z
    exact (Layers.interior_center _ ps 1 (by decide) z).trans
      ((Vertex.unit_iff v q' z).trans (and_congr_left' (Layers.interior_center P p 1 (by decide) _).symm))
  intro s
  simpa only [bn_coe,Reeve.binomialFactor,pow_zero,map_one,one_mul,pow_one] using
    Vertex.series_eq v q' s

/-- Both directions of the finite jet argument, including the exact
    next-row residual before any new correction is applied. -/
theorem paid_iff (P Q : Body) (k : ℕ) (F : PS) (hf : PowerSeries.constantCoeff F = 1) :
    ((∀ i, i ≤ k → cf i (jet (grades P)-jet (grades Q)) = cf i (jet F)) ↔
      ∀ i, i ≤ k → cf i (grades P) = cf i (grades Q * F)) ∧
    ((∀ i, i ≤ k → cf i (grades P) = cf i (grades Q * F)) →
      cf (k+1) (jet (grades P)-jet (grades Q)-jet F) =
        ((k+1:ℕ):Pol) * cf (k+1) (grades P-grades Q * F)) := by
  have hP := grades_unit P
  have hQ := grades_unit Q
  have hQF : PowerSeries.constantCoeff (grades Q * F) = 1 := by
    rw [map_mul,hQ,hf,one_mul]
  have forward (a : ∀ i, i ≤ k → cf i (grades P) = cf i (grades Q * F)) :
      ∀ i, i ≤ k → cf i (jet (grades P)) = cf i (jet (grades Q * F)) := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have e := jet_cancel_top hP hQF i (fun j hj => a j (by omega))
        (fun j _ hj => ih j hj (by omega))
      rw [a i hi,sub_self,mul_zero] at e
      exact sub_eq_zero.mp e
  constructor
  · constructor
    · intro a i hi
      refine jet_agree_rows hP hQF (k+1) ?_ i (by omega)
      intro r _ hr
      have e := a r (by omega)
      rw [map_sub] at e
      rw [jet_mul _ _ hQ hf,map_add,add_comm,←sub_eq_iff_eq_add]
      exact e
    intro a i hi
    rw [map_sub,forward a i hi,jet_mul _ _ hQ hf,map_add,add_sub_cancel_left]
  intro a
  have e := jet_cancel_top hP hQF (k+1) (fun j hj => a j (by omega))
      (fun j _ hj => forward a j (by omega))
  rw [sub_sub,←jet_mul _ _ hQ hf,map_sub,map_sub (cf (k+1)) (grades P)]
  exact e

end RefereeAudit
