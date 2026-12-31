import WaRelative

/-! Truncated bounds are enough. Every correction to a positive target
row is divisible by the grading shift and vanishes at one. The zero
first row lets the degree of the row of height i be at most i*m. -/
noncomputable section
namespace Persist.Horizon.Book.RelativeSupport
open Finset
set_option maxHeartbeats 2200000

structure Window (m i : ℕ) (P : Pol) : Prop where
  mass : P.eval 1 = 0
  lower : q^m ∣ P
  upper : P.natDegree ≤ i*m

namespace Window
variable {m i : ℕ} {P Q : Pol}

lemma zero : Window m i 0 :=
  ⟨Polynomial.eval_zero,dvd_zero _,by simp⟩

lemma add (p : Window m i P) (r : Window m i Q) : Window m i (P+Q) :=
  ⟨by rw [Polynomial.eval_add,p.mass,r.mass,add_zero],dvd_add p.lower r.lower,
    (Polynomial.natDegree_add_le _ _).trans (max_le p.upper r.upper)⟩

lemma sub (p : Window m i P) (r : Window m i Q) : Window m i (P-Q) :=
  ⟨by rw [Polynomial.eval_sub,p.mass,r.mass,sub_zero],dvd_sub p.lower r.lower,
    (Polynomial.natDegree_sub_le _ _).trans (max_le p.upper r.upper)⟩

lemma left {k : ℕ} (p : Window m i P) (r : Q.natDegree ≤ k*m) :
    Window m (k+i) (Q*P) := by
  refine ⟨by rw [Polynomial.eval_mul,p.mass,mul_zero],dvd_mul_of_dvd_right p.lower _,?_⟩
  rw [add_mul]
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add r p.upper)

lemma scale (a : ℕ) (p : Window m i P) : Window m i ((a:Pol)*P) := by
  simpa only [zero_add] using
    p.left (show (a:Pol).natDegree ≤ 0*m by rw [Polynomial.natDegree_natCast,zero_mul])

lemma sum (S : Finset ℕ) (f : ℕ → Pol) (h : ∀ j ∈ S, Window m i (f j)) :
    Window m i (∑ j ∈ S, f j) := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty];exact zero
  | @insert a S ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))
end Window

variable {n m i : ℕ} {p : PS}

lemma target_row (hp : Conforming n p) (hd : Covered n m p) (hi : 1 ≤ i)
    (hin : i ≤ n) : Window m i (cf i (targetSeries m p)) := by
  rw [target_coeff,if_neg (by omega : i ≠ 0),zero_add]
  by_cases e : i = 1
  · subst i
    rw [hp.2.1,mul_zero]
    exact Window.zero
  refine ⟨by rw [Polynomial.eval_mul,hp.2.2 _ hin,mul_zero],dvd_mul_right _ _,?_⟩
  have hx : (q^m).natDegree = m := Polynomial.natDegree_X_pow m
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [hx]
  exact (Nat.add_le_add_left (hd i hin) m).trans
    (by rw [←two_mul];exact Nat.mul_le_mul_right _ (by omega))

lemma target_jet (hp : Conforming n p) (hd : Covered n m p) (hin : i ≤ n) :
    Window m i (cf i (jet (targetSeries m p))) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases he : i=0
    · subst i
      rw [cf,PowerSeries.coeff_zero_eq_constantCoeff,jet_zero]
      exact Window.zero
    rw [jet_rec _ (target_constant hp _)]
    apply (Window.scale i (target_row hp hd (by omega) hin)).sub
    apply Window.sum
    intro j hj
    rw [mem_range] at hj
    have hv := (target_row hp hd (show 1 ≤ i-j by omega) (by omega)).left
      (ih j hj (by omega)).upper
    rwa [Nat.add_sub_of_le hj.le] at hv

end Persist.Horizon.Book.RelativeSupport
