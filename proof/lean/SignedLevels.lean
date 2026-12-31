import ZjWalls
import DhLaw

/-! The two-level law for reflexive IDP simplices. The signed degrees are
computed directly from the two input rationality certificates. No
nonnegativity assumption or membership in an assembly class is used. -/
noncomputable section
namespace RefereeAudit
open GeoJoin Persist Persist.CentralJoin Persist.Harmonic Persist.Growth
open Reeve Polynomial
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

variable {P Q : Body}

theorem signed_open (p : Quant P) (u : RationalAt false P) :
    ∃ v : RationalAt true P, amount true P v = amount false P u := by
  haveI := p.simple.ne
  have g := RationalSeries.rep (F:=series false P) u
  have hn := g.num_ne (model false P).nz
  let A := RationalSeries.num (F:=series false P) u
  let B := RationalSeries.denom (F:=series false P) u
  have ho : Clearing (series true P) (X*A) B := by
    refine ⟨g.nz,?_⟩
    rw [p.open_series,←closed,mul_left_comm,g.eq,Polynomial.coe_mul,Polynomial.coe_X]
  refine ⟨ho.rat,?_⟩
  rw [amount_of ho.rat (model _ _) ho,amount_of u (model _ _) g,
      qdeg_mul X_ne_zero hn,show qdeg X = 0 by rw [qdeg,flip_X,natDegree_C],zero_add]

theorem signed_join (p : Quant P) (q : Quant Q)
    (a : RationalAt false P) (b : RationalAt false Q) :
    ∃ c : RationalAt false (D P Q),
      amount false (D P Q) c = amount false P a + amount false Q b := by
  haveI := p.simple.ne
  haveI := q.simple.ne
  haveI := (quant p q).simple.ne
  have ha : RationalSeries (grades P) := by rw [←closed];exact a
  have hb : RationalSeries (grades Q) := by rw [←closed];exact b
  have f := RationalSeries.rep (F:=grades P) ha
  have g := RationalSeries.rep (F:=grades Q) hb
  have hn := f.num_ne (actual P).nz
  have hm := g.num_ne (actual Q).nz
  have hl := bn_nonzero 1 0 (by decide)
  have hr := bn_nonzero 1 2 (by decide)
  have k := one_grade.1
  have hc : Clearing (grades (D P Q))
      (bn 1 0 * Persist.plus 1 1 * ha.num * hb.num)
      (bn 1 2 * ha.denom * hb.denom) := by
    refine ⟨mul_ne_zero (mul_ne_zero hr f.nz) g.nz,?_⟩
    simp only [Polynomial.coe_mul,←f.eq,←g.eq]
    linear_combination ((ha.denom:GradedSeries)*(hb.denom:GradedSeries)) * D_grades p q
  have hd : RationalAt false (D P Q) := by rw [RationalAt,closed];exact hc.rat
  refine ⟨hd,?_⟩
  rw [amount_of hd (actual _) hc,amount_of a (actual P) f,amount_of b (actual Q) g,
    dim_D p.simple q.simple,qdeg_mul (mul_ne_zero (mul_ne_zero hl k) hn) hm,
    qdeg_mul (mul_ne_zero hl k) hn,qdeg_mul hl k,
    qdeg_mul (mul_ne_zero hr f.nz) g.nz,qdeg_mul hr f.nz,qdeg_bn,qdeg_bn,one_grade.2]
  omega

theorem reflexive_quant (p : Simple P) (hp : GeoJoin.idp P)
    (hw : UnitWalls P) (ho : insideOpen P 1 0) : Quant P := by
  have centre := (Layers.interior_center P p 1 (by decide) 0).mp ho
  exact ⟨p,hp,centre.imp (fun _ z => ⟨fun i => (z.1 i).le,z.2⟩),
    Joint.Trade.Threshold.threshold hw centre⟩

theorem two_levels (p : Simple P) (q : Simple Q)
    (hp : GeoJoin.idp P) (hq : GeoJoin.idp Q)
    (wp : UnitWalls P) (wq : UnitWalls Q)
    (op : insideOpen P 1 0) (oq : insideOpen Q 1 0) :
    let S := D P Q
    Simple S ∧ GeoJoin.idp S ∧ dim S = dim P + dim Q + 1 ∧ UnitWalls S ∧
    (∀ x, insideOpen S 1 x ↔ x = 0) ∧
    (bn 1 2 : GradedSeries) * grades S =
      (bn 1 0 : GradedSeries) * (Persist.plus 1 1 : GradedSeries) * grades P * grades Q ∧
    series true S = PowerSeries.X * grades S ∧
    (∀ n j, 0 < n → (genCount S n j : ℤ) =
      genCount P n j + (genCount Q n j : ℤ) + if n = 1 then extra j else 0) ∧
    (RationalAt false P → RationalAt false Q →
      ∀ s, ∃ (a : RationalAt s P) (b : RationalAt s Q) (c : RationalAt s S),
        amount s S c = amount s P a + amount s Q b) := by
  have u := reflexive_quant p hp wp op
  have v := reflexive_quant q hq wq oq
  have r := quant u v
  refine ⟨r.simple,r.idp,dim_D p q,wp.join wq,?_,D_grades u v,r.open_series,
    generator_law u v,?_⟩
  · intro x
    exact (Layers.interior_center _ r.simple 1 (by decide) x).trans (r.unique_interior x)
  intro a b s
  obtain ⟨c,hc⟩ := signed_join u v a b
  cases s
  · exact ⟨a,b,c,hc⟩
  obtain ⟨a',ha⟩ := signed_open u a
  obtain ⟨b',hb⟩ := signed_open v b
  obtain ⟨c',he⟩ := signed_open r c
  exact ⟨a',b',c',by rw [he,ha,hb,hc]⟩

#print axioms two_levels
end RefereeAudit
