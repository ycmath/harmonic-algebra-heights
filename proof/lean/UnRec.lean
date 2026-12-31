import UnPull

/-! Use the integral logarithmic-derivative recurrence. At height n
every nonlinear summand has degree strictly below n−1, so all those
summands disappear under any n−1 or more high differences. -/
noncomputable section
namespace Persist.Horizon.Book.Mixed
open PowerSeries Finset
set_option maxHeartbeats 2600000

def part (d : ℕ) (P : PS) (n : ℕ) (Y : PS) : Pol :=
  cf n (jet (extractRows d (P*Y)))

def errorTerm (d : ℕ) (P : PS) (n : ℕ) (Y : PS) : Pol :=
  ∑ i ∈ range n, part d P i Y * cf (n-i) (extractRows d (P*Y))

lemma part_rec (d : ℕ) (P : PS) (hp : constantCoeff P=1) (n : ℕ)
    (Y : PS) (hy : constantCoeff Y=1) :
    part d P n Y = (n:Pol)*cf n (extractRows d (P*Y)) - errorTerm d P n Y := by
  exact jet_rec _ (by simp [hp,hy]) _

lemma error_low (d r : ℕ) (hd : 0<d) (hr : 2≤r) (P : PS) (n : ℕ)
    (ih : ∀ i < n, Low d r i (part d P i)) :
    Low d r (n-1) (errorTerm d P n) := by
  refine Low.sum hd (range n) (fun i Y =>
      part d P i Y * cf (n-i) (extractRows d (P*Y))) ?_
  intro i hi
  rw [mem_range] at hi
  have e := (ih i hi).mul hd (low_row d r hr (n-i) (by omega) P)
  rwa [Nat.add_sub_of_le hi.le] at e

lemma part_act (d r : ℕ) (hd : 0<d) (hr : 2≤r) (P : PS) (hp : constantCoeff P=1)
    (n : ℕ) (A : List ℕ) (ha : ∀ a ∈ A, 0<a) (h : n≤A.length+1)
    (Y : PS) (hy : constantCoeff Y=1) :
    act d r A (part d P n) Y =
      (n:Pol)*cf (d*n) (P * (A.map (normDiff d r)).prod * Y) := by
  induction n using Nat.strong_induction_on generalizing A Y with
  | h n ih =>
    have hl : ∀ i < n, Low d r i (part d P i) := by
      intro i hi
      apply Low.of_exact
      intro B hb he Z hz
      rw [ih i hi B hb (by omega) Z hz]
      by_cases hi0 : i=0
      · rw [hi0,Nat.cast_zero,zero_mul]
      rw [off_charge d r hr B hb _ _ _ (by rw [he,add_mul,one_mul];omega),mul_zero]
    have he := error_low d r hd hr P n hl
    rw [congr_act hd r A Y hy (part_rec d P hp n),linear_act,
        he.apply hd A ha (by omega) Y hy,sub_zero]
    simp only [extract_cf,product_act]

end Persist.Horizon.Book.Mixed
