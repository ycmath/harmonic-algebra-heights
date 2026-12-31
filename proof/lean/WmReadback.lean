import WdCommon

/- Recover the quotient, interior relation and product ranks. -/
noncomputable section
namespace Persist.Horizon.Book.Amplify
open GeoJoin Harmonic Finset Growth CentralJoin Range PowerSeries
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

variable {n m d a b : ℕ} {P Q : Body} {p : PS}

def agree (n : ℕ) (F G : PS) := ∀ i, i ≤ n → cf i F = cf i G

lemma agree.mul {F G : PS} (e : agree n F G) (K : PS) : agree n (F*K) (G*K) := by
  intro i hi
  rw [cf,coeff_mul,coeff_mul]
  refine Finset.sum_congr rfl ?_
  intro x hx
  have := Finset.mem_antidiagonal.mp hx
  rw [show coeff x.1 F = coeff x.1 G from e x.1 (by omega)]

/-- A relative request is on the formal ratio itself, including at height zero. -/
theorem checked_ratio :
    RelativeRows n m P Q p ↔
    agree n (grades P * inv (grades Q)) (1 + C (q^m) * p) := by
  have right : grades Q * inv (grades Q) = 1 :=
    PowerSeries.mul_invOfUnit (grades Q) 1 (grades_unit Q)
  constructor
  · intro h
    have e : agree n (grades P) (grades Q * targetSeries m p) := h
    have t := e.mul (inv (grades Q))
    rwa [mul_right_comm (grades Q),right,one_mul] at t
  intro h
  have t := h.mul (grades Q)
  rw [mul_assoc, mul_comm (inv (grades Q)), right, mul_one, mul_comm _ (grades Q)] at t
  exact t

/-- Interior rows are prescribed one height farther. -/
theorem checked_interior (hp : Realizes P d a) (hq : Realizes Q d b)
    (h : RelativeRows n m P Q p) :
    agree (n+1) (Growth.series true P) (Growth.series true Q * targetSeries m p) := by
  rw [(Joint.Trade.Threshold.from_realizes hp).open_series,
      (Joint.Trade.Threshold.from_realizes hq).open_series, mul_assoc]
  intro i hi
  cases i with
  | zero => simp [cf]
  | succ i =>
    rw [cf,coeff_succ_X_mul,coeff_succ_X_mul]
    exact h i (by omega)

/-- Noninitial differences for the old product ranks are convolution coefficients. -/
theorem checked_ranks (s : Joint.Shared P Q) (h : RelativeRows n m P Q p) :
    ∀ i j, 0 < i → i ≤ n →
     (Module.finrank ℝ (old P i j) : ℤ) - Module.finrank ℝ (old Q i j) =
       (q^m * cf i (grades Q * p)).coeff j := by
  intro i j hi hu
  rw [Hidden.old_rank s hi,RelativeSupport.displacement h i hu]

/-- This named parameter cannot be instantiated by a fallback capacity. -/
theorem checked_scale (h m : ℕ) (w : minimal h ≤ m) :
    let z : Stretch := ⟨m / minimal h⟩
    m < @cap z h ∧ @cap z h ≤ 2*m ∧ minimal h ∣ @cap z h := by
  letI z : Stretch := ⟨m / minimal h⟩
  refine ⟨Nat.lt_mul_div_succ m (min_pos h),?_,min_dvd _⟩
  change minimal h*(m/minimal h + 1)≤2*m
  rw [mul_add,mul_one]
  have := Nat.mul_div_le m (minimal h)
  omega

/-- Require this particular, non-default stretch, for every eligible shift. -/
theorem checked_nondefault (hn : 1 ≤ n) (hm : minimal n ≤ m)
    (z : ℤ) (hp : Conforming n p) (hc : Covered n m p) :
    let s : Stretch := ⟨m/minimal n⟩
    ∃ t ∈ @stage s n (n-1), t.1 = z ∧ t.2.1 = 0 ∧ agrees n t (targetSeries m p) := by
  letI s : Stretch := ⟨m/minimal n⟩
  have hs := checked_scale n m hm
  have hg : @RoomFor s n m := ⟨(min_pos n).trans_le hm, hs.1.le, hs.2.1⟩
  have h := @prescribe_all s n m hg z p hp hc (n-1) (by omega)
  rwa [Nat.sub_add_cancel hn] at h

end Persist.Horizon.Book.Amplify
