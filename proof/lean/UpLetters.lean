import UpSlope

/-! The two faces of the coefficient support for arbitrary words. No
integrality of a simplex or global chain condition enters this proof. -/
noncomputable section
namespace Persist.Horizon.Book.Support
open PowerSeries
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

variable {M B : ℕ} {l : Word} {a b : ℤ}

lemma word_bound (hm : 1≤M) (hb : 0<B) (h : Fits M B l)
    (hp : ∀ i : ℕ, 0 < i → i≤M → 0 ≤ a*i+b*(1:ℕ))
    (hq : ∀ i k : ℕ, 0 < i → i≤M → i ∣ k → B≤k →
      0 ≤ a*(k:ℤ)+b*((k/i+1:ℕ):ℤ) ∧
      0 ≤ a*((k+i:ℕ):ℤ)+b*((k/i+1:ℕ):ℤ)) :
    Bound a b 0 (word l) := by
  induction l with
  | nil => rw [word_nil];exact bound_one le_rfl
  | cons x xs ih =>
    obtain ⟨hi,hu,he⟩ := h x (List.mem_cons_self ..)
    rw [word_cons]
    refine Bound.times ?_ (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))
    have hx : Bound a b 0 (p x.1) := bound_factor _ _ hi (hp x.1 hi hu)
    rw [sym]
    split
    · exact hx
    next hn =>
      obtain ⟨hd,hb'⟩ := he.resolve_left hn
      obtain ⟨hc,hq'⟩ := hq x.1 x.2 hi hu hd hb'
      have h₁ : Bound a b 0 (p 1) := bound_factor _ _ (by decide) (hp 1 (by decide) hm)
      rw [attach,step]
      exact (hx.times (h₁.pow _)).times
        ((bound_den _ _ hq').times (bound_factor _ _ (hb.trans_le hb') hc))

lemma affordable (M i j : ℕ) (h : i≤M*j) :
    0 ≤ (-1:ℤ)*i+(M:ℤ)*j := by
  have e : (i:ℤ) ≤ (M:ℤ)*j := by exact_mod_cast h
  omega

lemma low_word (hm : 1≤M) (hb : 0<B) (h : Fits M B l) :
    Bound (-1) M 0 (word l) := by
  refine word_bound hm hb h (fun i _ hi => affordable _ _ _ (by simpa using hi)) ?_
  intro i k _ hi hd _
  have e := Nat.mul_le_mul_right (k/i+1) hi
  rw [Nat.mul_add i,Nat.mul_div_cancel' hd,Nat.mul_one] at e
  exact ⟨affordable _ _ _ (le_trans (Nat.le_add_right ..) e),affordable _ _ _ e⟩

lemma high_word (hm : 1≤M) (hb : 0<B) (h : Fits M B l) :
    Bound ((B:ℤ)+1) (-(B:ℤ)) 0 (word l) := by
  refine word_bound hm hb h ?_ ?_
  · intro i hi _
    have h₁ : (B:ℤ) ≤ (B:ℤ)*i := by exact_mod_cast Nat.le_mul_of_pos_right B hi
    rw [add_mul,one_mul]
    simp only [Nat.cast_one,mul_one]
    omega
  intro i k _ _ _ hk
  have h₁ : (B:ℤ)*(k/i:ℕ) ≤ (B:ℤ)*k := by
    exact_mod_cast Nat.mul_le_mul_left B (Nat.div_le_self k i)
  have h₂ : 0 ≤ (B:ℤ)*i := by positivity
  simp only [Nat.cast_add,Nat.cast_one,add_mul,neg_mul,one_mul,mul_add,mul_one]
  constructor <;> omega

end Persist.Horizon.Book.Support
