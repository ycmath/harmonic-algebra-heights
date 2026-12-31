import Uniform
import Mathlib.RingTheory.Noetherian.Basic

/-! Encode the finite low-grade quotient in integral logarithmic
derivative coordinates. This is an additive map on units. The
integer multiplied by height in the leading row causes no ambiguity. -/
noncomputable section
namespace Persist.Horizon.Audit.Uniform
open GeoJoin Harmonic Finset Growth CentralJoin PowerSeries
open Book Book.Paired Range
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

variable {J : Property} {n m k : ℕ} {z : ℤ} {p r : PS}

abbrev Table (n m : ℕ) := Fin (n+1) → Fin m → ℤ
def code (n m : ℕ) (p : PS) : Table n m :=
  fun i j => (cf i.val (jet (targetSeries 0 p))).coeff j.val

lemma conform_add (hp : Conforming n p) (hr : Conforming n r) :
    Conforming n (p+r) := by
  refine ⟨by rw [map_add,hp.1,hr.1,zero_add],by rw [map_add,hp.2.1,hr.2.1,zero_add],?_⟩
  intro i hi
  rw [map_add,Polynomial.eval_add,hp.2.2 _ hi,hr.2.2 _ hi,zero_add]

lemma conform_right (hp : Conforming n p) (r : PS) : Conforming n (p*r) := by
  have zero (i : ℕ) (h : i≤1) : cf i (p*r) = 0 := by
    rw [cf,coeff_mul]
    apply sum_eq_zero
    intro x hx
    have := mem_antidiagonal.mp hx
    have e : cf x.1 p=0 := by
      rcases (show x.1=0 ∨ x.1=1 by omega) with t|t
      · rw [t,hp.1]
      rw [t,hp.2.1]
    exact mul_eq_zero_of_left e _
  refine ⟨zero 0 (by decide),zero 1 le_rfl,?_⟩
  intro i hi
  change Polynomial.evalRingHom (1:ℤ) _ = _
  rw [cf,coeff_mul,map_sum]
  apply sum_eq_zero
  intro x hx
  have := mem_antidiagonal.mp hx
  change Polynomial.eval (1:ℤ) _ = _
  rw [Polynomial.eval_mul,show (coeff x.1 p).eval 1=0 from hp.2.2 _ (by omega),zero_mul]

lemma conform_combine (hp : Conforming n p) (hr : Conforming n r) :
    Conforming n (combine 0 p r) := by
  simpa only [combine,pow_zero,map_one,one_mul] using
    conform_add (conform_add hp hr) (conform_right hp r)

lemma code_add (hp : Conforming n p) (hr : Conforming n r) (m : ℕ) :
    code n m (combine 0 p r) = code n m p + code n m r := by
  funext i j
  simp only [code,Pi.add_apply,target_combine,
    jet_mul _ _ (target_constant hp _) (target_constant hr _),map_add,Polynomial.coeff_add]

def reverse (p : PS) := Book.inv (targetSeries 0 p) - 1

lemma target_reverse (p : PS) :
    targetSeries 0 (reverse p) = Book.inv (targetSeries 0 p) := by
  rw [reverse,targetSeries,pow_zero,map_one,one_mul,add_sub_cancel]

lemma target_cancel (hp : Conforming n p) :
    targetSeries 0 (reverse p) * targetSeries 0 p = 1 := by
  rw [target_reverse]
  exact PowerSeries.invOfUnit_mul _ 1 (target_constant hp _)

lemma reverse_constant (hp : Conforming n p) :
    constantCoeff (targetSeries 0 (reverse p)) = 1 := by
  have e := congrArg (constantCoeff (R:=Pol)) (target_cancel hp)
  rwa [map_mul,target_constant hp _,mul_one,map_one] at e

lemma reverse_jet (hp : Conforming n p) :
    jet (targetSeries 0 (reverse p)) = -jet (targetSeries 0 p) := by
  have e := jet_mul _ _ (reverse_constant hp) (target_constant hp 0)
  rw [target_cancel hp,show jet 1 = 0 by simp [jet]] at e
  exact eq_neg_of_add_eq_zero_left e.symm

lemma code_neg (hp : Conforming n p) (m : ℕ) : code n m (reverse p) = - code n m p := by
  funext i j
  simp only [code,Pi.neg_apply,reverse_jet hp,map_neg,Polynomial.coeff_neg]

lemma Built.reverse_pair (hn : 1 ≤ n) (a : Built J n 0 z p) :
    Built J n 0 (-z) (reverse p) := by
  obtain ⟨P,Q,d,i,j,hp,hq,hz,h⟩ := a.pair
  have t : Recorded n Q P (targetSeries 0 (reverse p)) := by
    refine ⟨fun k => (h.ordinary k).symm,fun i j hi => (h.same i j hi).symm,?_⟩
    intro k hk he
    rw [reverse_jet a.valid,map_neg,←h.condition k hk he,←map_neg,neg_sub]
  have hr : RelativeRows n 0 Q P (reverse p) :=
    agrees.rows (t:=(0,0,jet (grades Q)-jet (grades P)))
      t.condition (reverse_constant a.valid) rfl
  exact ⟨force_zero hn (Joint.shared hq.real hp.real t.ordinary t.same) hr,
    Q,P,d,j,i,hq,hp,by omega,t⟩

lemma zero_code_divides (hp : Conforming n p) (h : code n m p = 0) :
    ∀ i, i≤n → q^m ∣ cf i p := by
  have all (i : ℕ) (hi : i≤n) : q^m ∣ cf i (jet (targetSeries 0 p)) := by
    refine Polynomial.X_pow_dvd_iff.mpr ?_
    intro j hj
    exact congrFun (congrFun h ⟨i,by omega⟩) ⟨j,hj⟩
  intro i hi
  by_cases hz : i=0
  · rw [hz,hp.1]; exact dvd_zero _
  have hsum : q^m ∣ ∑ k ∈ range i, cf k (jet (targetSeries 0 p)) *
      cf (i-k) (targetSeries 0 p) := by
    apply Finset.dvd_sum
    intro k hk
    exact dvd_mul_of_dvd_left (all k ((mem_range.mp hk).le.trans hi)) _
  have e := dvd_add (all i hi) hsum
  rw [jet_rec _ (target_constant hp _),sub_add_cancel,target_coeff,
    if_neg hz,zero_add,pow_zero,one_mul] at e
  apply Polynomial.X_pow_dvd_iff.mpr
  intro j hj
  have zero := Polynomial.X_pow_dvd_iff.mp e j hj
  rw [Polynomial.coeff_natCast_mul] at zero
  exact (mul_eq_zero.mp zero).resolve_left (Int.ofNat_ne_zero.mpr hz)

end Persist.Horizon.Audit.Uniform
