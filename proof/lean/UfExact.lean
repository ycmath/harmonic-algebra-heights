import UfBroken

/-! Saturation and absence of an exact L-packet also suffice.
    Two positive first exponents would incur two start-up costs. -/
noncomputable section
namespace Persist.Horizon.Factors
open GeoJoin Finset
open scoped Classical
variable [sc : Scale]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

variable (t : Data)

lemma pay_subadd (a b : RLabel t) :
    pay (coin t true) (a+b) ≤ pay (coin t true) a + pay (coin t true) b := by
  unfold pay
  rw [←sum_add_distrib]
  exact sum_le_sum fun i _ => Pack.subadd _ (coin_ok t true i) _ _

lemma unbroken {n : ℕ} (v : Label t)
    (hp : pay (coin t true) (rest t v) < L) (hx : 0 < v none)
    (he : v none + 1 + pay (coin t true) (rest t v) = L*n) :
    ¬broken t true n v := by
  rintro ⟨a,b,ha,hb,rfl,u,w,hu,hw,rfl⟩
  have e : rest t (u+w)=rest t u+rest t w := rfl
  rw [e] at hp
  rw [Pi.add_apply,e,Nat.mul_add] at he
  rw [Pi.add_apply] at hx
  simp only [amount,take,if_true,UnitGap.wob] at hu hw
  have hl := pay_subadd t (rest t u) (rest t w)
  have h₀ := Nat.le_mul_of_pos_right L ha
  have h₁ := Nat.le_mul_of_pos_right L hb
  split_ifs at hu hw <;> omega

lemma possible (v : Label t) (n : ℕ)
    (he : v none + 1 + pay (coin t true) (rest t v) = L*n) :
    charge t true v ≤ L*n := by
  simp only [amount,take,if_true,UnitGap.wob]
  split <;> omega

/-- The tail is not restricted to grades below the budget. The excess or
deficit is recorded by adding both natural numbers to opposite sides. -/
theorem exact_T {n : ℕ} (hn : 2≤n) (v : Label t) :
    (charge t true v ≤ L*n ∧ ¬broken t true n v) ↔
      pay (coin t true) (rest t v) < L ∧
      v none + 1 + pay (coin t true) (rest t v) = L*n := by
  have h := Nat.mul_le_mul_left L hn
  rw [Nat.mul_two] at h
  constructor
  · rintro ⟨hc,hb⟩
    obtain ⟨hp,_,he⟩ := must_fill t hn v hc hb
    exact ⟨hp,he⟩
  rintro ⟨hp,he⟩
  exact ⟨possible t v n he,unbroken t v hp (by omega) he⟩

end Persist.Horizon.Factors
