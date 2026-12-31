import UkLow
import UpSlope

/-! The first three charge rows suffice for the tail left by a correction
of the first Hilbert row. The grade can increase by at most the added
charge, and it cannot decrease. -/
noncomputable section
namespace Persist.Horizon.Book
open PowerSeries Finset
set_option maxHeartbeats 2000000

def Front (F : PS) (n j : ℕ) : Prop :=
  Starts F n (q^j) ∧
    ∀ u i, u ≤ n+2 → (cf u F).coeff i ≠ 0 → j ≤ i ∧ n+i ≤ j+u

theorem front_one : Front 1 0 0 := by
  refine ⟨by rw [pow_zero]; exact Starts.one,?_⟩
  intro u i _ hi
  have he := Support.bound_one (a:=1) (b:=-1) (t:=0) le_rfl u i hi
  omega

namespace Front
variable {F G : PS} {n j m i : ℕ}

theorem mul (h : Front F n j) (g : Front G m i) :
    Front (F*G) (n+m) (j+i) := by
  refine ⟨by rw [pow_add];exact h.1.mul g.1,?_⟩
  intro u r hu hr
  obtain ⟨a,b,c,d,rfl,rfl,hc,hd⟩ := Support.coeff_pair hr
  have ha : n ≤ a := le_of_not_gt fun hn => hc (by rw [h.1.below _ hn,Polynomial.coeff_zero])
  have hb : m ≤ b := le_of_not_gt fun hm => hd (by rw [g.1.below _ hm,Polynomial.coeff_zero])
  have hp := h.2 _ _ (show a ≤ n+2 by omega) hc
  have hq := g.2 _ _ (show b ≤ m+2 by omega) hd
  omega

theorem pow_base (h : Front F 0 0) (r : ℕ) : Front (F^r) 0 0 := by
  induction r with
  | zero => rw [pow_zero]; exact front_one
  | succ r ih => rw [pow_succ];exact ih.mul h

theorem sub_far {a : Pol} (h : Front F n j) (g : Starts G m a) (hm : n+2 < m) :
    Front (F-G) n j := by
  refine ⟨h.1.sub g (by omega),?_⟩
  intro u i hu
  rw [map_sub,g.below _ (by omega),sub_zero]
  exact h.2 _ _ hu

theorem add_far {a : Pol} (h : Front F n j) (g : Starts G m a) (hm : n+2 < m) :
    Front (F+G) n j := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro u hu
    rw [map_add,h.1.below _ hu,g.below _ (by omega),add_zero]
  · rw [map_add,h.1.at_n,g.below _ (by omega),add_zero]
  intro u i hu
  rw [map_add,g.below _ (by omega),add_zero]
  exact h.2 _ _ hu
end Front

theorem front_mono (n j : ℕ) : Front (mono n j) n j := by
  refine ⟨Starts.single n j,?_⟩
  intro u i _ hi
  obtain ⟨rfl,rfl⟩ := Support.mono_only hi
  omega

theorem front_p (a : ℕ) (ha : 0<a) : Front (p a) 0 0 := by
  refine ⟨by rw [pow_zero];exact Starts.const (p_zero a),?_⟩
  intro u i _ hi
  have he := Support.bound_factor (a:=1) (b:=-1) a 1 ha (by omega) u i hi
  omega

theorem front_fill (n : ℕ) : Front (word (fill n)) 0 0 := by
  have he : word (fill n)=p 1 ^ n := by simp [word,fill,sym]
  rw [he]
  exact (front_p 1 (by decide)).pow_base n

private lemma front_den_zero (a : ℕ) (ha : 0<a) : Front (den a 0) 0 0 := by
  refine ⟨by rw [pow_zero];exact Starts.const (den_zero a 0 ha),?_⟩
  intro u i _ hi
  have he := Support.bound_den (a:=1) (b:=-1) a 0 (by omega) u i hi
  omega

private lemma front_factor (b i : ℕ) (hb : 3 ≤ b) : Front (factor b i) 0 0 := by
  have e := den_factor b i (by omega)
  rw [den,sub_mul,one_mul,sub_eq_iff_eq_add] at e
  have hs := (Starts.single b i).mul_right (factor_zero b i)
  rw [e]
  exact front_one.add_far hs (by omega)

private lemma front_step (a b : ℕ) (ha : 0<a) (hb : 3 ≤ b) :
    Front (step a b - 1) b (b/a+1) := by
  have he : step a b - 1 = mono b (b/a+1) * den a 0 * factor b (b/a+1) := by
    rw [step]
    nth_rw 1 [←den_factor b (b/a+1) (by omega)]
    rw [←sub_mul,den,den,den,mul_sub,mul_one,mono_mul,add_zero]
    ring
  rw [he]
  exact ((front_mono b _).mul (front_den_zero a ha)).mul (front_factor _ _ hb)

theorem front_low (d a b : ℕ) (ha : 0<a) (hb : 3 ≤ b) (h : b+2 < d) :
    Front (diffWord (low d a b)) b (b/a+1) := by
  have he : diffWord (low d a b) = p a * p 1 ^ a * (step a b - step a d) := by
    simp [diffWord,low,sym,show b≠0 by omega,show d≠0 by omega,attach,mul_sub]
  have hs := (front_step a b ha hb).sub_far (front_step a d ha (by omega)).1 h
  rw [sub_sub_sub_cancel_right] at hs
  rw [he]
  simpa only [zero_add] using
    ((front_p a ha).mul ((front_p 1 (by decide)).pow_base a)).mul hs

theorem front_penny (d : ℕ) (hd : 12 ≤ d) :
    Front (diffWord (penny d)) 1 1 := by
  have h1 : (1 - mono 1 1) * p 1 = 1 := den_factor 1 1 (by decide)
  have he : diffWord (penny d) =
      mono 1 1 * p 1 ^ 2 + (step 1 d - 1) * p 1 ^ 2 := by
    simp only [diffWord,penny,word_cons,word_nil,mul_one,sym,show d≠0 by omega,
      if_false,if_true,attach,pow_one]
    linear_combination p 1 * h1
  rw [he]
  have hq := (front_p 1 (by decide)).pow_base 2
  exact ((front_mono 1 1).mul hq).add_far
    ((front_step 1 d (by decide) (by omega)).1.mul_right (by simp)) (by omega)

end Persist.Horizon.Book
