import YrRead

/-! A bit records the charge of a prefix with no cost lost on
splitting. The empty prefix is always permitted. -/
noncomputable section
namespace Persist.Twelve.Read
open Finset
open scoped Classical
set_option maxHeartbeats 1800000

lemma zero_bill (c : Shape) : bill c 0 = 0 := by simp [bill]

lemma prefix_iff (c : Shape) (a b z n : ℕ) :
    (prefixes c a b n).testBit z = true ↔
      ∃ k, k ≤ n ∧ bill c k+bill c (a-k)=bill c a ∧ bill c k ≤ z ∧
        b.testBit (z-bill c k)=true := by
  induction n with
  | zero => simp [prefixes,zero_bill]
  | succ n ih =>
    rw [prefixes]
    split
    · next h =>
      rw [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
          decide_eq_true_eq,ih]
      constructor
      · rintro (⟨k,hk,he,hl,hb⟩|⟨hz,hb⟩)
        · exact ⟨k,by omega,he,hl,hb⟩
        exact ⟨n+1,le_rfl,h,hz,hb⟩
      rintro ⟨k,hk,he,hl,hb⟩
      by_cases e : k=n+1
      · subst k;exact Or.inr ⟨hl,hb⟩
      exact Or.inl ⟨k,by omega,he,hl,hb⟩
    next h =>
      rw [ih]
      constructor
      · rintro ⟨k,hk,he,hl,hb⟩
        exact ⟨k,by omega,he,hl,hb⟩
      rintro ⟨k,hk,he,hl,hb⟩
      have hne : k≠n+1 := by rintro rfl;exact h he
      exact ⟨k,by omega,he,hl,hb⟩

lemma advance_iff (c : Shape) (a b z : ℕ) :
    (advance c a b).testBit z = true ↔
      ∃ k, k ≤ a ∧ bill c k+bill c (a-k)=bill c a ∧ bill c k ≤ z ∧
        b.testBit (z-bill c k)=true :=
  prefix_iff c a b z a

end Persist.Twelve.Read
