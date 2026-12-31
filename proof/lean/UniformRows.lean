import UniformCore

/-! Graded correction at a fixed height. All later rows are allowed to
change. They are paid for at their own height, including cross terms. -/
noncomputable section
namespace Persist.Horizon.Audit.Uniform
open GeoJoin Harmonic Finset Growth CentralJoin PowerSeries
open Book Book.Paired Range
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

variable {J : Property} {n m k : ℕ} {z : ℤ} {p r : PS}

/-- No degree bound on g. The elementary factor for X^s has shift m+s. -/
lemma shift_row [Closed J] (hn : 1 ≤ n) (hm : minimal n ≤ m) (hk : 2 ≤ k)
    (g : Pol) (a : Built J n m z p) :
    ∃ r, Built J n m z r ∧ (∀ i, i < k → cf i r = cf i p) ∧
      cf k r = cf k p + (q-1)*g := by
  induction g using Polynomial.induction_on' generalizing p with
  | add g h ig ih =>
    obtain ⟨b,hb,lo,top⟩ := ig a
    obtain ⟨c,hc,lo',top'⟩ := ih hb
    refine ⟨c,hc,fun i hi => (lo' _ hi).trans (lo _ hi),?_⟩
    rw [top',top,mul_add,add_assoc]
  | monomial s c =>
    have hb := a.combine_pair hn (monomial_step (J:=J) hn hm hk s c)
    rw [add_zero] at hb
    refine ⟨_,hb,?_,?_⟩
    · intro i hi
      rw [combine_row a.valid.1 _ _ _ _ hi.le,if_neg (ne_of_lt hi),add_zero]
    rw [combine_row a.valid.1 _ _ _ _ le_rfl,if_pos rfl]

lemma fix_row [Closed J] (hn : 1 ≤ n) (hm : minimal n ≤ m) (hk : 2 ≤ k)
    (a : Built J n m z p) (f : Pol) (hf : f.eval 1 = 0) (hkn : k ≤ n) :
    ∃ r, Built J n m z r ∧ (∀ i, i < k → cf i r = cf i p) ∧ cf k r = f := by
  have h : q-1 ∣ f-cf k p := by
    rw [q,←Polynomial.C_1 (R:=ℤ),Polynomial.dvd_iff_isRoot,Polynomial.IsRoot.def,
      Polynomial.eval_sub,hf,a.valid.2.2 k hkn,sub_zero]
  obtain ⟨g,hg⟩ := h
  obtain ⟨r,hr,lo,top⟩ := shift_row hn hm hk g a
  exact ⟨r,hr,lo,by rw [top,←hg,add_sub_cancel]⟩

lemma build_to [Closed J] (hn : 1 ≤ n) (hm : minimal n ≤ m)
    (z : ℤ) (hp : Conforming n p) (k : ℕ) (hk : k ≤ n) :
    ∃ r, Built J n m z r ∧ ∀ i, i ≤ k → cf i r = cf i p := by
  induction k with
  | zero =>
    refine ⟨0,built_zero hn hm z,?_⟩
    intro i hi
    rw [show i=0 by omega,hp.1,map_zero]
  | succ k ih =>
    obtain ⟨a,ha,ok⟩ := ih (by omega)
    by_cases e : k = 0
    · subst k
      refine ⟨a,ha,?_⟩
      intro i hi
      by_cases h : i=1
      · rw [h,ha.valid.2.1,hp.2.1]
      exact ok i (by omega)
    obtain ⟨r,hr,lo,top⟩ := fix_row hn hm (show 2 ≤ k+1 by omega)
      ha (cf (k+1) p) (hp.2.2 _ hk) hk
    refine ⟨r,hr,?_⟩
    intro i hi
    rcases hi.eq_or_lt with e|e
    · rwa [e]
    exact (lo _ e).trans (ok _ (by omega))

lemma jet_match {F G : PS} (hf : constantCoeff F=1) (hg : constantCoeff G=1)
    (h : ∀ i, i≤n → cf i F=cf i G) (k : ℕ) (hk : k≤n) :
    cf k (jet F) = cf k (jet G) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [jet_rec _ hf,jet_rec _ hg,h _ hk]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [ih i (mem_range.mp hi) (by have := mem_range.mp hi; omega),h (k-i) (by omega)]

lemma pair_of_prefix (a : Built J n m z r) (hp : Conforming n p)
    (h : ∀ i, i≤n → cf i r = cf i p) : PairIn J n m z p := by
  obtain ⟨P,Q,d,i,j,pp,qq,hz,w⟩ := a.pair
  refine ⟨P,Q,d,i,j,pp,qq,hz,w.ordinary,w.same,?_⟩
  intro k hk he
  rw [w.condition k hk he]
  refine jet_match (target_constant a.valid m) (target_constant hp m) ?_ k he
  intro t ht
  rw [target_coeff,target_coeff,h _ ht]

theorem uniform_pair [Closed J] (hn : 1 ≤ n) (hm : minimal n ≤ m)
    (z : ℤ) (hp : Conforming n p) : PairIn J n m z p := by
  obtain ⟨_,a,h⟩ := build_to (J:=J) hn hm z hp n le_rfl
  exact pair_of_prefix a hp h

end Persist.Horizon.Audit.Uniform
