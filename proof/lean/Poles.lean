import WgFinal

/-! The normalized series on the actual family admits a denominator
made of exactly d period binomials. The list retains repetitions.
It is not asserted that this presentation is reduced. -/
noncomputable section
namespace Persist.Horizon.Audit
open GeoJoin Finset Reeve Polynomial Growth CentralJoin Reader
open scoped Classical
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 220000

def denomList (l : List ℕ) : BiPoly := (l.map (fun e => bn 1 e)).prod

@[simp] theorem denomList_nil : denomList [] = 1 := rfl

theorem denomList_cons (e : ℕ) (l : List ℕ) :
    denomList (e :: l) = bn 1 e * denomList l := by
  simp [denomList]

theorem denomList_append (l m : List ℕ) :
    denomList (l ++ m) = denomList l * denomList m := by
  simp [denomList]

def PolesAt (P : Body) (d : ℕ) : Prop :=
  ∃ (l : List ℕ) (N : BiPoly), l.length = d ∧ (∀ e ∈ l, 0 < e) ∧
    N.natDegree ≤ d ∧ Clearing (Reader.norm P) N (denomList l)

lemma PolesAt.point : PolesAt GeoJoin.pure 0 := by
  obtain ⟨E,he,hc⟩ := pure_formula
  rw [mul_one,he.unique (actual_grades _)] at hc
  refine ⟨[],1,rfl,by simp,by simp,?_⟩
  rw [denomList_nil]
  refine ⟨one_ne_zero,?_⟩
  rw [Polynomial.coe_one,one_mul,Reader.norm,hc,Polynomial.coe_one]

open Corner in
lemma PolesAt.seed [sc : Scale] (t : Data) (s : Bool) :
    PolesAt (body t s) (4+t.k+t.l) := by
  have hd : 4+t.k+t.l = Fintype.card (Reg t)+1 := by rw [reg_count]; omega
  rw [hd]
  refine ⟨horizontal t s :: (univ : Finset (Reg t)).toList.map (radix t s),
    Reader.numerator t s,?_,?_,(body_numerator t s).bound,?_⟩
  · simp
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hor_pos t s
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    exact rad_pos t s i
  rw [denomList_cons,denomList,List.map_map,Finset.prod_map_toList]
  exact body_clearing t s

variable {P Q : Body} {d e : ℕ}

lemma PolesAt.insert (p : PolesAt P d) (q : PolesAt Q e)
    (v : P.V) (hq : Quant Q) : PolesAt (Vertex.S P Q v) (d+e) := by
  obtain ⟨l,N,hl,pl,bdN,hN⟩ := p
  obtain ⟨m,M,hm,pm,bdM,hM⟩ := q
  refine ⟨l ++ m,N*M,by simp [hl,hm],?_,
    natDegree_mul_le.trans (Nat.add_le_add bdN bdM),?_⟩
  · intro i hi
    exact (List.mem_append.mp hi).elim (pl i) (pm i)
  rw [denomList_append]
  refine ⟨mul_ne_zero hN.nz hM.nz,?_⟩
  rw [norm_vertex v hq,Polynomial.coe_mul,Polynomial.coe_mul,mul_mul_mul_comm,hN.eq,hM.eq]

lemma PolesAt.double (p : PolesAt P d) (q : PolesAt Q e)
    (hp : Quant P) (hq : Quant Q) : PolesAt (D P Q) (d+e+1) := by
  obtain ⟨l,N,hl,pl,bdN,hN⟩ := p
  obtain ⟨m,M,hm,pm,bdM,hM⟩ := q
  refine ⟨(l ++ m) ++ [2],N*M*Persist.plus 1 1,by simp [hl,hm,Nat.add_assoc],?_,
    natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_mul_le.trans (Nat.add_le_add bdN bdM)) lead_plus.bound),?_⟩
  · intro i hi
    rcases List.mem_append.mp hi with h | h
    · exact (List.mem_append.mp h).elim (pl i) (pm i)
    simpa only [List.mem_singleton.mp h] using (show 0 < (2:ℕ) by decide)
  rw [denomList_append,denomList_append,denomList_cons,denomList_nil,mul_one]
  refine ⟨mul_ne_zero (mul_ne_zero hN.nz hM.nz) (Corner.factor_ne _),?_⟩
  rw [Polynomial.coe_mul,Polynomial.coe_mul,Polynomial.coe_mul,Polynomial.coe_mul,mul_assoc,norm_D hp hq,←hN.eq,←hM.eq]
  ring

theorem family_poles (h : Reader.Family P) :
    ∃ (l : List ℕ) (N : BiPoly), l.length = dim P ∧ (∀ e ∈ l, 0 < e) ∧
      N.natDegree ≤ dim P ∧ Clearing (Reader.norm P) N (denomList l) := by
  change PolesAt P (dim P)
  induction h with
  | point =>
    rw [Reader.Certified.point.real.2.2.1]
    exact PolesAt.point
  | seed t s =>
    rw [(Reader.Certified.seed t s).real.2.2.1]
    exact PolesAt.seed t s
  | insert v p q ih jh =>
    obtain ⟨_,ha⟩ := p.certified
    obtain ⟨_,hb⟩ := q.certified
    rw [(ha.insert hb v).real.2.2.1]
    exact ih.insert jh v (Joint.Trade.Threshold.from_realizes hb.real)
  | double p q ih jh =>
    obtain ⟨_,ha⟩ := p.certified
    obtain ⟨_,hb⟩ := q.certified
    rw [(ha.double hb).real.2.2.1]
    exact ih.double jh (Joint.Trade.Threshold.from_realizes ha.real)
      (Joint.Trade.Threshold.from_realizes hb.real)

end Persist.Horizon.Audit
