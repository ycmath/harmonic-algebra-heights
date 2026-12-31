import YfBroken

/-! Saturation and absence of an exact 12-packet also suffice.
    Two positive first exponents would incur two start-up costs. -/
noncomputable section
namespace Persist.Twelve.Factors
open GeoJoin Finset
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

variable (t : Data)

lemma pay_subadd (a b : RLabel t) :
    pay (coin t true) (a+b) ≤ pay (coin t true) a + pay (coin t true) b := by
  unfold pay
  rw [←sum_add_distrib]
  exact sum_le_sum fun i _ => Pack.subadd _ (coin_ok t true i) _ _

lemma no_multiple {u w : RLabel t} (h : ¬hit (coin t true) (u+w))
    (hu : pay (coin t true) u + pay (coin t true) w = pay (coin t true) (u+w))
    {a : ℕ} (ha : 0<a) : pay (coin t true) u ≠ 12*a := by
  intro e
  by_cases he : a=1
  · subst a
    exact h ⟨u,w,rfl,e,hu⟩
  have hh : ¬hit (coin t true) u := by
    rintro ⟨x,y,rfl,hx,hy⟩
    refine h ⟨x,y+w,(add_assoc x y w).symm,hx,?_⟩
    have h₁ := pay_subadd t y w
    have h₂ := pay_subadd t x (y+w)
    rw [←add_assoc] at h₂
    omega
  have := Pack.bound _ (coin_ok t true) u hh
  omega

lemma unbroken {n : ℕ} (v : Label t)
    (hp : ¬hit (coin t true) (rest t v)) (hx : 0 < v none)
    (he : v none + 1 + pay (coin t true) (rest t v) = 12*n) :
    ¬broken t true n v := by
  rintro ⟨a,b,ha,hb,rfl,u,w,hu,hw,rfl⟩
  have e : rest t (u+w)=rest t u+rest t w := rfl
  rw [e] at hp
  rw [Pi.add_apply,e] at he
  rw [Pi.add_apply] at hx
  simp only [amount,take,if_true,UnitGap.wob] at hu hw
  have hl := pay_subadd t (rest t u) (rest t w)
  have hg : pay (coin t true) (rest t u)+pay (coin t true) (rest t w) =
      pay (coin t true) (rest t u+rest t w) := by
    split_ifs at hu hw <;> omega
  have h₀ := no_multiple t hp hg ha
  rw [add_comm (rest t u)] at hp hg
  have h₁ := no_multiple t hp (by simpa only [add_comm (pay _ (rest t w))] using hg) hb
  split_ifs at hu hw <;> omega

lemma possible (v : Label t) (n : ℕ)
    (he : v none + 1 + pay (coin t true) (rest t v) = 12*n) :
    charge t true v ≤ 12*n := by
  simp only [amount,take,if_true,UnitGap.wob]
  split <;> omega

theorem T_off (n j : ℕ) (hn : 2≤n) (he : ¬ ∃ d : ℕ,d≤17 ∧ j+1+d=12*n) :
    Nat.card (Fresh t true n j)=0 := by
  apply Nat.card_eq_zero.mpr
  left
  refine ⟨?_⟩
  rintro ⟨v,hc,hj,hb⟩
  obtain ⟨hp,_,ha⟩ := must_fill t hn v hc hb
  have hu := Pack.bound _ (coin_ok t true) (rest t v) hp
  have h := regular t true (rest t v)
  rw [length] at hj
  exact he ⟨pay (coin t true) (rest t v)-size (rest t v),by omega,by omega⟩

end Persist.Twelve.Factors
