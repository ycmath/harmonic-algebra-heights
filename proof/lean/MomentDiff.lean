import NegativeRec
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Derivative

/-! Forward differences of the value and first derivative of graded rows.
    The extra difference pays for differentiating a pole factor. -/
noncomputable section
namespace Persist.Horizon.Audit.Moment
open GeoJoin Reeve Polynomial Growth CentralJoin Reader
open scoped fwdDiff
set_option maxHeartbeats 1300000

/-- A homogeneous grading row, differentiated in the grading variable. -/
def weight (H : ℤ[X]) : ℤ := (derivative H).eval 1

def mass (F : GradedSeries) (s : ℕ) : ℕ → ℤ :=
  fun n => atRow 1 F (n+s)

def first (F : GradedSeries) (s : ℕ) : ℕ → ℤ :=
  fun n => weight (PowerSeries.coeff (n+s) F)

lemma mass_step (F : GradedSeries) (s e : ℕ) :
    mass ((bn 1 e : GradedSeries)*F) (s+1) = Δ_[1] (mass F s) := by
  funext n
  rw [mass,←add_assoc,bin_step,step,one_pow,one_mul,fwdDiff,mass,mass,
    show n+1+s=n+s+1 by omega]

lemma first_step (F : GradedSeries) (s e : ℕ) :
    first ((bn 1 e : GradedSeries)*F) (s+1) =
      Δ_[1] (first F s) + (-(e:ℤ)) • mass F s := by
  funext n
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,fwdDiff,first,first,first,mass,atRow,
      ←add_assoc,show n+1+s=n+s+1 by omega,bn,pow_one,coe_sub,coe_one,coe_mul,
      coe_C,coe_X,sub_mul,one_mul,mul_assoc,map_sub,PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul]
  simp only [weight,map_sub,derivative_mul,derivative_X_pow,eval_sub,eval_add,
    eval_mul,eval_C,eval_pow,eval_X,one_pow]
  ring

lemma differences (l : List ℕ) (F : GradedSeries) (s : ℕ)
    (hz : ∀ n, PowerSeries.coeff (n+s+l.length)
        ((denomList l : GradedSeries)*F) = 0) :
    Δ_[1] ^[l.length] (mass F s) = 0 ∧ Δ_[1] ^[l.length+1] (first F s) = 0 := by
  induction l generalizing F s with
  | nil =>
    simp only [List.length_nil,Nat.add_zero,denomList_nil,coe_one,one_mul] at hz
    constructor
    · funext n
      simp [mass,atRow,hz]
    · funext n
      simp [first,weight,hz,fwdDiff]
  | cons e l ih =>
    have eq : ∀ n, PowerSeries.coeff (n+(s+1)+l.length)
        ((denomList l : GradedSeries)*((bn 1 e : GradedSeries)*F)) = 0 := by
      intro n
      rw [←mul_assoc,mul_comm (denomList l : GradedSeries),←coe_mul,←denomList_cons,
        show n+(s+1)+l.length=n+s+(e::l).length by simp; omega,hz]
    obtain ⟨hv,hm⟩ := ih _ _ eq
    rw [mass_step,←Function.iterate_succ_apply] at hv
    rw [first_step,fwdDiff_iter_add, fwdDiff_iter_const_smul, hv,smul_zero,add_zero,
      ←Function.iterate_succ_apply] at hm
    exact ⟨hv,hm⟩

/-- Newton's shift identity at a prime discards all the intermediate differences. -/
lemma return_prime {k p : ℕ} (hp : p.Prime) (hk : k ≤ p)
    {f : ℕ → ℤ} (h : Δ_[1] ^[k] f = 0) : f p ≡ f 0 [ZMOD (p:ℤ)] := by
  have hz : Δ_[1] ^[p] f = 0 := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hk
    rw [hr,Nat.add_comm,Function.iterate_add_apply,h]
    exact Function.iterate_fixed (show Δ_[1] (0 : ℕ → ℤ) = 0 by
      funext n; simp [fwdDiff]) r
  have hs := shift_eq_sum_fwdDiff_iter (1:ℕ) f p 0
  rw [smul_eq_mul,mul_one,zero_add,Finset.sum_range_succ',Nat.choose_zero_right,
      one_smul,Function.iterate_zero_apply] at hs
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd,hs,add_sub_cancel_right]
  apply Finset.dvd_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rcases (show i+1 ≤ p by omega).eq_or_lt with e|e
  · rw [e,hz,Pi.zero_apply,smul_zero]
    exact dvd_zero _
  rw [nsmul_eq_mul]
  exact dvd_mul_of_dvd_left (Nat.cast_dvd_cast (hp.dvd_choose_self (by omega) e)) _

end Persist.Horizon.Audit.Moment
