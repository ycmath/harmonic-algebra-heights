import DiagPower

/-! Sharpness for the formal products of linear factors. No realization
of these coefficient lists with common geometric data is claimed here. -/
noncomputable section
namespace Persist.Horizon.Audit.Diagonal
open PowerSeries
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 210000

namespace Newton

lemma rows_from_bins (l m : List ℕ) (n : ℕ)
    (h : ∀ i, 0 < i → i ≤ n → binSum l i = binSum m i) : equalRows l m n := by
  apply (equivalence l m n).mpr
  induction n with
  | zero =>
    intro i hi hj
    omega
  | succ n ih =>
    have low := ih (fun i hi hj => h i hi (by omega))
    intro i hi hj
    by_cases w : i ≤ n
    · exact low i hi w
    rw [show i=n+1 by omega]
    have e := choose_gap low
    rw [h (n+1) (by omega) le_rfl,sub_self,mul_zero] at e
    exact sub_eq_zero.mp e

lemma bin_append (l m : List ℕ) (k : ℕ) :
    binSum (l++m) k = binSum l k + binSum m k := by simp [binSum]

lemma bin_zero (l : List ℕ) : binSum l 0 = (l.length : ℤ) := by
  induction l with
  | nil => simp [binSum]
  | cons d l ih =>
    change (d.choose 0:ℤ)+binSum l 0=_
    rw [ih,Nat.choose_zero_right,List.length_cons,Nat.cast_add,add_comm]

lemma bin_shift (l : List ℕ) (k : ℕ) :
    binSum (l.map Nat.succ) (k+1) = binSum l k + binSum l (k+1) := by
  induction l with
  | nil => simp [binSum]
  | cons d l ih =>
    change ((d+1).choose (k+1):ℤ) + binSum (l.map Nat.succ) (k+1) =
      (d.choose k:ℤ)+binSum l k + ((d.choose (k+1):ℤ)+binSum l (k+1))
    rw [Nat.choose_succ_succ',Nat.cast_add,ih]
    ring

def increase (p : List ℕ × List ℕ) : List ℕ × List ℕ :=
  (p.1.map Nat.succ ++ p.2,p.2.map Nat.succ ++ p.1)

def imbalance (p : List ℕ × List ℕ) (k : ℕ) := binSum p.1 k-binSum p.2 k

lemma inc_zero (p : List ℕ × List ℕ) : imbalance (increase p) 0=0 := by
  simp [imbalance,increase,bin_zero,add_comm]

lemma inc_step (p : List ℕ × List ℕ) (k : ℕ) :
    imbalance (increase p) (k+1) = imbalance p k := by
  simp only [imbalance,increase,bin_append,bin_shift]
  ring

def family (lo a b : ℕ) : ℕ → List ℕ × List ℕ
  | 0 => (List.replicate a lo,List.replicate b lo)
  | n+1 => increase (family lo a b n)

lemma family_bins (lo a b n k : ℕ) (h : k ≤ n) :
    imbalance (family lo a b n) k = if k=n then (a:ℤ)-b else 0 := by
  induction n generalizing k with
  | zero =>
    rw [show k=0 by omega]
    simp [family,imbalance,bin_zero]
  | succ n ih =>
    cases k with
    | zero => rw [family,inc_zero,if_neg (by omega)]
    | succ k =>
      rw [family,inc_step,ih k (by omega)]
      simp

lemma family_interval (lo a b n : ℕ) :
    ∀ x ∈ (family lo a b n).1 ++ (family lo a b n).2, lo ≤ x ∧ x ≤ lo+n := by
  induction n with
  | zero =>
    intro x hx
    simp only [family,List.mem_append,List.mem_replicate] at hx
    rcases hx with h|h <;> omega
  | succ n ih =>
    intro x hx
    simp only [family,increase,List.mem_append,List.mem_map] at hx
    rcases hx with ((⟨y,hy,rfl⟩|hy)|(⟨y,hy,rfl⟩|hy))
    · have := ih y (List.mem_append.mpr (Or.inl hy))
      omega
    · have := ih x (List.mem_append.mpr (Or.inr hy))
      omega
    · have := ih y (List.mem_append.mpr (Or.inr hy))
      omega
    have := ih x (List.mem_append.mpr (Or.inl hy))
    omega

end Newton
open Newton

/-- For linear-factor lists alone the difference group is exactly n!ℤ,
    even with equal list lengths and entries confined to [lo, lo+n+1]. -/
theorem factorial_exact_for_lists (n lo : ℕ) (hn : 2 ≤ n) (z : ℤ) :
    (∃ l m : List ℕ, l.length=m.length ∧
      (∀ x ∈ l++m, lo ≤ x ∧ x ≤ lo+(n+1)) ∧
      (∀ i, i ≤ n → coeff i (atoms l) = coeff i (atoms m)) ∧
      coeff (n+1) (atoms l) - coeff (n+1) (atoms m) = z) ↔ (n.factorial:ℤ) ∣ z := by
  constructor
  · rintro ⟨l,m,_,_,h,rfl⟩
    exact factorial_step l m n hn h
  rintro ⟨y,rfl⟩
  let c : ℤ := (-1:ℤ)^n*y
  let a := c.toNat
  let b := (-c).toNat
  let p := family lo a b (n+1)
  have eq : (a:ℤ)-b=c := by unfold a b;omega
  have low (i : ℕ) (hi : i≤n) : binSum p.1 i = binSum p.2 i := by
    exact sub_eq_zero.mp ((family_bins lo a b (n+1) i (by omega)).trans (if_neg (by omega)))
  have he := rows_from_bins p.1 p.2 n (fun i _ hi => low i hi)
  have hlen := low 0 (by omega)
  rw [bin_zero,bin_zero] at hlen
  refine ⟨p.1,p.2,Int.ofNat_inj.mp hlen,family_interval lo a b (n+1),he,?_⟩
  have top : binSum p.1 (n+1) - binSum p.2 (n+1) = c :=
    (family_bins lo a b (n+1) (n+1) le_rfl).trans ((if_pos rfl).trans eq)
  rw [factorial_formula p.1 p.2 n he,top,show c=(-1:ℤ)^n*y from rfl,
    ←mul_assoc ((-1:ℤ)^n),←mul_pow]
  simp

end Persist.Horizon.Audit.Diagonal
