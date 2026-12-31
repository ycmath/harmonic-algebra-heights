import UhTrade
import UkSpace
import UmFinal

/-! Integer combinations of traces are all realized by pairs of
reflexive IDP simplices. Each insertion contributes the same extra
logarithmic derivative on both sides. -/
noncomputable section
namespace Persist.Horizon.Book
open GeoJoin Harmonic Finset Growth CentralJoin
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

lemma jet_vertex {P Q : Body} (v : P.V) (h : Quant Q) :
    jet (grades (Vertex.S P Q v)) =
      jet (bn 1 0 : PS) + (jet (grades P) + jet (grades Q)) := by
  have hp : PowerSeries.constantCoeff (grades P) = 1 := by
    rw [←PowerSeries.coeff_zero_eq_constantCoeff]
    exact (actual_grades P).at_zero
  have hq : PowerSeries.constantCoeff (grades Q) = 1 := by
    rw [←PowerSeries.coeff_zero_eq_constantCoeff]
    exact (actual_grades Q).at_zero
  have hb : PowerSeries.constantCoeff (bn 1 0 : PS) = 1 := by
    rw [bn_coe,Reeve.binomialFactor,pow_zero,map_one,one_mul,pow_one]
    simp
  have ht : PowerSeries.constantCoeff (grades P * grades Q) = 1 := by
    rw [map_mul,hp,hq,one_mul]
  rw [Vertex.closed_eq v h,mul_assoc,jet_mul _ _ hb ht,jet_mul _ _ hp hq]

variable {d : ℕ} {t u : Trace}

theorem Actual.of_valid {l : Word} (h : Valid d l) : Actual d (entry d l) := by
  obtain ⟨c,rfl,hw⟩ := h
  letI : Scale := c
  obtain ⟨s,he,hg⟩ := realize l hw
  obtain ⟨hp,hq,ho⟩ := Match.realize s
  refine ⟨body s true,body s false,4+s.k+s.l,1,0,hp,hq,ho,?_,?_,hg⟩
  · simp [entry]
  rw [he,he]
  rfl

theorem Actual.zero (d : ℕ) : Actual d 0 := by
  have h : Realizes GeoJoin.pure 0 0 := Joint.Trade.point_core.realizes
  refine ⟨GeoJoin.pure,GeoJoin.pure,0,0,0,h,h,fun _ => rfl,?_,?_,?_⟩
  · simp
  · simp
  intro n j _
  simp

theorem Actual.add (h : Actual d t) (k : Actual d u) : Actual d (t+u) := by
  obtain ⟨P,Q,r,a,b,hp,hq,ho,hη,hj,hg⟩ := h
  obtain ⟨R,T,s,c,e,hr,ht,ko,kη,kj,kg⟩ := k
  let v : P.V := hp.1.ne.some
  let w : Q.V := hq.1.ne.some
  have qR := Joint.Trade.Threshold.from_realizes hr
  have qT := Joint.Trade.Threshold.from_realizes ht
  refine ⟨Vertex.S P R v,Vertex.S Q T w,r+s,a+c,b+e,
    Twelve.Join.joined v hp hr,Twelve.Join.joined w hq ht,
    Twelve.Join.ordinary v w qR qT ho ko,?_,?_,?_⟩
  · rw [Prod.fst_add,←hη,←kη,Nat.cast_add,Nat.cast_add]
    ring
  · rw [jet_vertex v qR,jet_vertex w qT,Prod.snd_add,Prod.snd_add,←hj,←kj]
    abel
  intro n j hn
  rw [Twelve.Join.delta v w qR qT n j (by omega),hg n j hn,kg n j hn,
    Prod.snd_add,Prod.fst_add,mul_add,Polynomial.coeff_add]

theorem Actual.neg (h : Actual d t) : Actual d (-t) := by
  obtain ⟨P,Q,r,a,b,hp,hq,ho,hη,hj,hg⟩ := h
  refine ⟨Q,P,r,b,a,hq,hp,fun n => (ho n).symm,?_,?_,?_⟩
  · rw [Prod.fst_neg,←hη,neg_sub]
  · rw [Prod.snd_neg,Prod.snd_neg,←hj,neg_sub]
  intro n j hn
  rw [Prod.snd_neg,Prod.fst_neg,mul_neg,Polynomial.coeff_neg,←hg n j hn,neg_sub]

theorem Actual.smul (h : Actual d t) (a : ℤ) : Actual d (a • t) := by
  induction a using Int.induction_on with
  | zero => rw [zero_smul]; exact Actual.zero d
  | succ i ih =>
    rw [add_smul,one_smul]
    exact ih.add h
  | pred i ih =>
    rw [sub_smul,one_smul,sub_eq_add_neg]
    exact ih.add h.neg

theorem actual {d M B : ℕ} {t : Trace} (h : t ∈ Cells d M B) : Actual d t := by
  unfold Cells at h
  refine Submodule.span_induction (p := fun t _ => Actual d t) ?_ (Actual.zero d)
    (fun _ _ _ _ hp hq => hp.add hq) (fun a _ _ hp => hp.smul a) h
  rintro _ ⟨l,hl,_,rfl⟩
  exact Actual.of_valid hl

end Persist.Horizon.Book
