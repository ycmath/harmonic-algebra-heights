import UpFits

/-! Linear bounds on the two exponents, with a signed intercept.
The intercept lets a strict inequality survive multiplication by a
factor satisfying a weak one. -/
noncomputable section
namespace Persist.Horizon.Book.Support
open Finset PowerSeries
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 210000

def Bound (a b t : ℤ) (F : PS) : Prop :=
  ∀ n j : ℕ, (cf n F).coeff j ≠ 0 → t ≤ a*(n:ℤ) + b*(j:ℤ)

variable {a b t u : ℤ} {F G : PS}

lemma coeff_pair {n j : ℕ} (h : (cf n (F*G)).coeff j ≠ 0) :
    ∃ i k r s : ℕ, i+k=n ∧ r+s=j ∧
        (cf i F).coeff r ≠ 0 ∧ (cf k G).coeff s ≠ 0 := by
  rw [cf,coeff_mul,Polynomial.finset_sum_coeff] at h
  obtain ⟨⟨i,k⟩,hik,hp⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [Polynomial.coeff_mul] at hp
  obtain ⟨⟨r,s⟩,hrs,hc⟩ := exists_ne_zero_of_sum_ne_zero hp
  exact ⟨i,k,r,s,mem_antidiagonal.mp hik,mem_antidiagonal.mp hrs,
    left_ne_zero_of_mul hc,right_ne_zero_of_mul hc⟩

lemma mono_only {i k n j : ℕ} (h : (cf n (mono i k)).coeff j ≠ 0) :
    n=i ∧ j=k := by
  rw [cf,mono,coeff_monomial] at h
  by_cases hn : n=i
  · rw [if_pos hn,q,Polynomial.coeff_X_pow] at h
    exact ⟨hn,by split_ifs at h <;> simp_all⟩
  rw [if_neg hn,Polynomial.coeff_zero] at h
  exact (h rfl).elim

lemma bound_mono (i k : ℕ) (h : t ≤ a*(i:ℤ)+b*(k:ℤ)) : Bound a b t (mono i k) := by
  intro n j hn
  obtain ⟨rfl,rfl⟩ := mono_only hn
  exact h

lemma bound_one (ht : t≤0) : Bound a b t 1 := by
  have e : mono 0 0=1 := by rw [mono,pow_zero,←X_pow_eq,pow_zero]
  rw [←e]
  exact bound_mono _ _ (by simpa using ht)

lemma Bound.add (h : Bound a b t F) (k : Bound a b t G) : Bound a b t (F+G) := by
  intro n j hj
  rw [map_add,Polynomial.coeff_add] at hj
  by_cases e : (cf n F).coeff j=0
  · rw [e,zero_add] at hj
    exact k n j hj
  exact h n j e

lemma Bound.sub (h : Bound a b t F) (k : Bound a b t G) : Bound a b t (F-G) := by
  intro n j hj
  rw [map_sub,Polynomial.coeff_sub] at hj
  by_cases e : (cf n F).coeff j=0
  · apply k n j
    intro f
    exact hj (by rw [e,f,sub_zero])
  exact h n j e

lemma Bound.mul (h : Bound a b t F) (k : Bound a b u G) :
    Bound a b (t+u) (F*G) := by
  intro n j hj
  obtain ⟨i,k',r,s,rfl,rfl,hi,hk⟩ := coeff_pair hj
  have hx := h i r hi
  have hy := k k' s hk
  rw [Nat.cast_add,Nat.cast_add,mul_add,mul_add]
  omega

lemma Bound.times (h : Bound a b t F) (k : Bound a b 0 G) :
    Bound a b t (F*G) := by simpa only [add_zero] using h.mul k

lemma Bound.pow (h : Bound a b 0 F) (n : ℕ) : Bound a b 0 (F^n) := by
  induction n with
  | zero => rw [pow_zero];exact bound_one le_rfl
  | succ n ih => rw [pow_succ];exact ih.times h

lemma bound_factor (i k : ℕ) (hi : 0 < i) (h : 0 ≤ a*(i:ℤ)+b*(k:ℤ)) :
    Bound a b 0 (factor i k) := by
  have e := den_factor i k hi
  rw [den,sub_mul,one_mul,sub_eq_iff_eq_add] at e
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro j hj
    rw [e,map_add,Polynomial.coeff_add] at hj
    by_cases ho : (cf n 1).coeff j=0
    · rw [ho,zero_add] at hj
      obtain ⟨i',m,k',l,hm,hl,h₁,h₂⟩ := coeff_pair hj
      obtain ⟨rfl,rfl⟩ := mono_only h₁
      have hx := ih m (by omega) l h₂
      rw [←hm,←hl,Nat.cast_add,Nat.cast_add,mul_add,mul_add]
      omega
    exact bound_one le_rfl n j ho

lemma bound_den (i k : ℕ) (h : 0 ≤ a*(i:ℤ)+b*(k:ℤ)) :
    Bound a b 0 (den i k) := (bound_one le_rfl).sub (bound_mono i k h)

end Persist.Horizon.Book.Support
