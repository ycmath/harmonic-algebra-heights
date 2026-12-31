import WjFinal

/-! A product of actual pairs can use different capacities. Work with
the unshifted correction p in the quotient 1 + q^m p. -/
noncomputable section
namespace Persist.Horizon.Audit.Uniform
open GeoJoin Harmonic Finset Growth CentralJoin PowerSeries
open Book Book.Paired Range
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

variable {J : Property} {n m k : ℕ} {z y : ℤ} {p r : PS}

/-- Multiplication in the group of prescribed quotient series, in
coordinates based at 1 and with the common grade factor removed. -/
def combine (m : ℕ) (p r : PS) : PS := p + r + C (q^m) * (p*r)

theorem target_combine (m : ℕ) (p r : PS) :
    targetSeries m (combine m p r) = targetSeries m p * targetSeries m r := by
  unfold targetSeries combine
  ring

structure Built (J : Property) (n m : ℕ) (z : ℤ) (p : PS) : Prop where
  valid : Conforming n p
  pair : PairIn J n m z p

lemma Built.combine_pair [Closed J] (hn : 1 ≤ n)
    (a : Built J n m z p) (b : Built J n m y r) :
    Built J n m (z+y) (combine m p r) := by
  obtain ⟨P,Q,d,i,j,hp,hq,hz,h⟩ := a.pair
  obtain ⟨U,V,e,f,g,hu,hv,hy,w⟩ := b.pair
  let v := hp.real.1.ne.some
  let v' := hq.real.1.ne.some
  have hp' := hp.join hu v
  have hq' := hq.join hv v'
  have hf := target_constant a.valid m
  have hg := target_constant b.valid m
  have t := h.prod w hf hg v v'
    (Joint.Trade.Threshold.from_realizes hu.real) (Joint.Trade.Threshold.from_realizes hv.real)
  rw [←target_combine] at t
  have hc : constantCoeff (targetSeries m (combine m p r))=1 := by
    rw [target_combine,map_mul,hf,hg,one_mul]
  have hr : RelativeRows n m (Vertex.S P U v) (Vertex.S Q V v') (combine m p r) :=
    agrees.rows (t:=(0,0,jet (grades (Vertex.S P U v))-jet (grades (Vertex.S Q V v'))))
      t.condition hc rfl
  exact ⟨force_zero hn (Joint.shared hp'.real hq'.real t.ordinary t.same) hr,
    _,_,d+e,i+f,j+g,hp',hq',by omega,t⟩

lemma Built.replace {m' : ℕ} (a : Built J n m z p) (hr : Conforming n r)
    (he : targetSeries m p = targetSeries m' r) : Built J n m' z r := by
  obtain ⟨P,Q,d,i,j,hp,hq,hz,h⟩ := a.pair
  rw [he] at h
  exact ⟨hr,P,Q,d,i,j,hp,hq,hz,h⟩

lemma base [Closed J] (hn : 1 ≤ n) (hm : minimal n ≤ m)
    (z : ℤ) (hp : Conforming n p) (hc : Covered n m p) : Built J n m z p := by
  obtain ⟨s,h⟩ := scale_for n m hm
  letI := s
  exact ⟨hp,prescription J h hn z p hp hc⟩

lemma built_zero [Closed J] (hn : 1 ≤ n) (hm : minimal n ≤ m)
    (z : ℤ) : Built J n m z 0 :=
  base hn hm z (by simp [Conforming]) (by intro i _; simp)

lemma monomial_valid (n : ℕ) (hk : 2 ≤ k) {f : Pol} (hf : f.eval 1 = 0) :
    Conforming n (monomial k f) := by
  unfold Conforming
  rw [cf,coeff_monomial,coeff_monomial,if_neg (by omega),if_neg (by omega)]
  refine ⟨rfl,rfl,fun i _ => ?_⟩
  rw [coeff_monomial]
  split
  · exact hf
  exact Polynomial.eval_zero

lemma monomial_step [Closed J] (hn : 1 ≤ n) (hm : minimal n ≤ m)
    (hk : 2 ≤ k) (s : ℕ) (a : ℤ) :
    Built J n m 0 (monomial k ((q-1)*Polynomial.monomial s a)) := by
  let f : Pol := (q-1)*Polynomial.C a
  have h : f.natDegree ≤ 1 := by
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C,add_zero]
    exact (Polynomial.natDegree_sub_le _ _).trans (by simp [q])
  have hv : f.eval 1 = 0 := by simp [f,q]
  have hd : Covered n (m+s) (monomial k f) := by
    intro i _
    rw [cf,coeff_monomial]
    split
    · have := min_pos n
      omega
    simp
  have u : Built J n (m+s) 0 (monomial k f) :=
    base hn (by omega) 0 (monomial_valid n hk hv) hd
  refine u.replace (monomial_valid n hk (by simp [q])) ?_
  ext i : 1
  change cf i _ = cf i _
  rw [target_coeff,target_coeff,add_right_inj,cf,coeff_monomial,coeff_monomial]
  split
  · rw [pow_add,←Polynomial.C_mul_X_pow_eq_monomial]
    unfold f q
    ring
  simp

lemma lower_product {f : Pol} (hp : cf 0 p = 0) (i : ℕ) (hi : i ≤ k) :
    cf i (p * monomial k f) = 0 := by
  rw [cf,coeff_mul]
  refine sum_eq_zero ?_
  intro v hv
  have he := mem_antidiagonal.mp hv
  rw [coeff_monomial]
  split
  · rw [show v.1=0 by omega,show coeff 0 p = 0 from hp,zero_mul]
  exact mul_zero _

lemma combine_row (hp : cf 0 p = 0) (m k : ℕ) (f : Pol) (i : ℕ) (hi : i ≤ k) :
    cf i (combine m p (monomial k f)) = cf i p + if i=k then f else 0 := by
  rw [combine,map_add,map_add,cf,coeff_C_mul,coeff_monomial,
    show coeff i (p * monomial k f) = 0 from lower_product hp i hi,mul_zero,add_zero]

end Persist.Horizon.Audit.Uniform
