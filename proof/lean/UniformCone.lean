import UniformLattice
import WmReadback

/-! The actual low image is strictly smaller than the image of formal
admissible quotient templates. The obstruction below is geometric,
unlike non-saturation in ambient logarithmic coordinates. -/
noncomputable section
namespace Persist.Horizon.Audit.Uniform
open GeoJoin Harmonic Finset Growth CentralJoin PowerSeries
open Book Book.Paired Range
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

variable {n m : ℕ} {z : ℤ} {p : PS}

def Kseries (P : Body) := Reeve.binomialFactor 1 0 * grades P

lemma Kseries_dvd (P : Body) [Nonempty P.V] (i : ℕ) : q^i ∣ cf i (Kseries P) :=
  Polynomial.X_pow_dvd_iff.mpr (Persist.row_cone P i)

lemma Kseries_zero (P : Body) : cf 0 (Kseries P) = 1 := by
  simp [Kseries,Reeve.binomialFactor,cf,coeff_zero_eq_constantCoeff,grades_unit]

theorem Built.cone (a : Built Reader.membership n 0 z p) :
    ∀ i, i≤n → q^i ∣ cf i p := by
  obtain ⟨P,Q,d,u,v,hp,hq,_,r⟩ := a.pair
  haveI := hp.real.1.ne
  haveI := hq.real.1.ne
  have h : Amplify.agree n (grades P) (grades Q * targetSeries 0 p) := r.rows a.valid
  have he := h.mul (Reeve.binomialFactor 1 0)
  rw [target_zero,mul_add,mul_one,add_mul,mul_right_comm (grades Q) p,
    mul_comm (grades Q) (Reeve.binomialFactor 1 0),mul_comm (grades P)] at he
  change Amplify.agree n (Kseries P) (Kseries Q + Kseries Q*p) at he
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have e := he i hi
    rw [map_add,mul_comm,cf,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_range_succ,Nat.sub_self,show coeff 0 (Kseries Q) = 1 from Kseries_zero _,mul_one] at e
    have hs : q^i ∣ ∑ k ∈ range i, cf k p * cf (i-k) (Kseries Q) := by
      apply Finset.dvd_sum
      intro k hk
      have hv := mem_range.mp hk
      have hdiv := mul_dvd_mul (ih k hv (hv.le.trans hi)) (Kseries_dvd Q (i-k))
      rwa [←pow_add,Nat.add_sub_of_le hv.le] at hdiv
    have hm := Kseries_dvd P i
    rw [cf,e] at hm
    have ha := dvd_sub hm (Kseries_dvd Q i)
    rw [add_sub_cancel_left] at ha
    have hb := dvd_sub ha hs
    rwa [add_sub_cancel_left] at hb

/-- Every integer multiple of this example is a legitimate formal
request, but only the zero multiple has a geometrically attainable table. -/
def blocked (n : ℕ) (a : ℤ) : PS :=
  monomial n (Polynomial.C a * move (n-2))

lemma blocked_valid (hn : 2≤n) (a : ℤ) : Conforming n (blocked n a) :=
  monomial_valid n hn (by simp [move,q])

lemma blocked_code (hn : 2≤n) (m : ℕ) (a : ℤ) :
    code n m (blocked n a) = a • code n m (blocked n 1) := by
  funext i j
  rw [Pi.smul_apply,Pi.smul_apply,code,code,blocked,blocked,
    last_jet (by omega) _ (Nat.le_of_lt_succ i.isLt),
    last_jet (by omega) _ (Nat.le_of_lt_succ i.isLt),zsmul_eq_mul]
  split
  · rw [Polynomial.C_1,one_mul,Polynomial.coeff_natCast_mul,
      Polynomial.coeff_natCast_mul,Polynomial.coeff_C_mul,Int.cast_id]
    ring
  simp

theorem infinite_index_direction (hn : 2≤n) (hm : minimal n ≤ m) (a : ℤ) :
    a • code n m (blocked n 1) ∈ lowGroup n m (by omega) ↔ a=0 := by
  constructor
  · intro h
    rw [←blocked_code hn m a] at h
    have b := (low_iff (by omega) hm 0 (blocked n a)).mpr ⟨blocked_valid hn a,h⟩
    have e := Polynomial.X_pow_dvd_iff.mp (b.cone n le_rfl) (n-1) (by omega)
    rw [blocked,cf,coeff_monomial,if_pos rfl,Polynomial.coeff_C_mul,step_coeff,
      if_neg (by omega),if_pos (by omega)] at e
    simpa using e
  rintro rfl
  rw [zero_smul]
  exact AddSubgroup.zero_mem _

end Persist.Horizon.Audit.Uniform
