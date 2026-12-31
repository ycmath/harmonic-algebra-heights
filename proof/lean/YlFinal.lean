import YlDigits

/-! Read both rows and transport the second row to every later
height. The absence of other degrees is part of the proof. -/
noncomputable section
namespace Persist.Twelve.Read
open GeoJoin Harmonic Finset
open scoped Classical
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 190000

lemma empty_balance (l : List (Data × ℤ)) (n j : ℕ)
    (h : ∀ t, Join.inc t n j=0) : Join.balance l n j=0 := by
  induction l with
  | nil => rfl
  | cons z l ih => simp [Join.balance,h] at ih ⊢

lemma large_head (t : Data) (s : Bool) (j : ℕ) (h : 12 < j) :
    genCount (body t s) 1 j = 0 := by
  rw [counted_gen]
  apply Nat.card_eq_zero.mpr
  left
  refine ⟨?_⟩
  rintro ⟨x,hc,hj,_⟩
  have := charge_ge t s x
  omega

lemma tail_at (t : Data) (n j d : ℕ) (hn : 2 ≤ n) (hd : d ≤ 17) (he : j+1+d=12*n) :
    Join.inc t n j=Join.inc t 2 (23-d) := by
  rw [no_right t n j hn,no_right t 2 _ (by decide),counted_gen,counted_gen,
    Factors.T_tail t _ _ d hn he,Factors.T_tail t 2 _ d (by decide) (by omega)]

theorem check (l : List (Data × ℤ)) (hm : Join.mass l < 1000000)
    (hh : (l.map fun z => z.2 * ((head z.1 true:ℤ) - head z.1 false)).sum = 0)
    (ht : (l.map fun z => z.2 * (tail z.1:ℤ)).sum = 0) :
    ∀ n j, 0 < n → Join.balance l n j = 0 := by
  rw [←packed_head] at hh
  rw [←packed_tail] at ht
  have h₁ := unpack 13 (Join.balance l 1) (fun i => safe l hm 1 i (by decide)) hh
  have h₂ := unpack 18 (fun d => Join.balance l 2 (23-d))
    (fun d => safe l hm 2 (23-d) (by decide)) ht
  intro n j hn
  by_cases h : n=1
  · subst n
    by_cases e : j < 13
    · exact h₁ _ e
    apply empty_balance
    intro t
    rw [Join.inc,large_head _ _ _ (by omega),large_head _ _ _ (by omega),sub_self]
  have hn' : 2 ≤ n := by omega
  by_cases he : ∃ d : ℕ, d≤17 ∧ j+1+d=12*n
  · obtain ⟨d,hd,hj⟩ := he
    have hz : Join.balance l n j = Join.balance l 2 (23-d) := by
      simp only [Join.balance,tail_at _ n j d hn' hd hj]
    exact hz.trans (h₂ d (by omega))
  apply empty_balance
  intro t
  rw [no_right t n j hn',counted_gen,Factors.T_off t _ _ hn' he,Nat.cast_zero]

end Persist.Twelve.Read
