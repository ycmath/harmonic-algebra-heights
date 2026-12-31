import UpSlope

/-! Pull a linear bound through row extraction, then through the jet.
After removing the constant one of the series each correction uses a
strictly earlier coefficient of the jet. -/
noncomputable section
namespace Persist.Horizon.Book.Support
open PowerSeries
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 210000

variable {a b : ℤ} {F : PS}

lemma Bound.extract (h : Bound a b 0 F) (d : ℕ) :
    Bound (a*d) b 0 (extractRows d F) := by
  intro n j hn
  rw [extract_cf] at hn
  have hx := h _ _ hn
  rwa [Nat.cast_mul,← mul_assoc] at hx

lemma Bound.euler (h : Bound a b 0 F) :
    Bound a b 0 (X * PowerSeries.derivative Pol F) := by
  intro n j hn
  have he : cf n (X * PowerSeries.derivative Pol F) = (n:Pol)*cf n F := by
    cases n with
    | zero => simp [cf]
    | succ n =>
      rw [cf,coeff_succ_X_mul,coeff_derivative,Nat.cast_add,Nat.cast_one,mul_comm]
  rw [he,Polynomial.coeff_natCast_mul] at hn
  exact h _ _ (right_ne_zero_of_mul hn)

lemma Bound.jet_bound (h : Bound a b 0 F) (hf : constantCoeff F=1) :
    Bound a b 0 (jet F) := by
  have corr : Bound a b 0 (1-F) := (bound_one le_rfl).sub h
  have he : jet F = X * PowerSeries.derivative Pol F + jet F * (1-F) := by
    rw [mul_sub,mul_one,jet_times F hf,add_sub_cancel]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro j hj
    rw [he,map_add,Polynomial.coeff_add] at hj
    by_cases e : (cf n (X*PowerSeries.derivative Pol F)).coeff j=0
    · rw [e,zero_add] at hj
      obtain ⟨i,k,r,s,hn,hj',hx,hy⟩ := coeff_pair hj
      have hk : k≠0 := by
        intro eq
        subst k
        rw [cf,coeff_zero_eq_constantCoeff,map_sub,map_one,hf,sub_self,
          Polynomial.coeff_zero] at hy
        exact hy rfl
      have hu := ih i (by omega) r hx
      have hv := corr k s hy
      rw [←hn,←hj',Nat.cast_add,Nat.cast_add,mul_add,mul_add]
      omega
    exact h.euler _ _ e

end Persist.Horizon.Book.Support
